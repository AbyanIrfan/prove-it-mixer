import ProveItMixer.Reach

/-!
# Judging a whole design

A `Design` is what the AI proposes. `accept` runs every check on it, and
`accept_certified` proves what an accepted design guarantees.
-/

/-- A proposed mixer. Position `i` is in group `groups[i]`, and group `k` must
have exactly `budgets[k]` ones. -/
structure Design where
  groups : List Nat
  budgets : List Nat
  start : Bits
  pairs : List (Nat × Nat)

namespace Design

def size (d : Design) : Nat := d.groups.length

def group (d : Design) (i : Nat) : Nat := d.groups.getD i 0

def budget (d : Design) (k : Nat) : Nat := d.budgets.getD k 0

/-- Everything that can be wrong with a design. -/
inductive Problem where
  | unknownGroup (group : Nat)
  | startLength (got want : Nat)
  | startBudget (group got want : Nat)
  | badPair (issue : Issue)
  | gap (i j : Nat)
  deriving Repr, DecidableEq

def groupProblems (d : Design) : List Problem :=
  (d.groups.filter fun k => d.budgets.length ≤ k).map .unknownGroup

def lengthProblems (d : Design) : List Problem :=
  if d.start.length = d.size then [] else [.startLength d.start.length d.size]

def budgetProblems (d : Design) : List Problem :=
  ((List.range d.budgets.length).filter fun k =>
    groupWeight d.group k d.start ≠ d.budget k).map fun k =>
      .startBudget k (groupWeight d.group k d.start) (d.budget k)

def pairProblems (d : Design) : List Problem :=
  match check d.size d.group d.pairs with
  | none => []
  | some issue => [.badPair issue]

def gapProblems (d : Design) : List Problem :=
  match findGap d.size d.group d.pairs with
  | none => []
  | some (i, j) => [.gap i j]

/-- Run every check. An empty list means the design is accepted. -/
def problems (d : Design) : List Problem :=
  d.groupProblems ++ d.lengthProblems ++ d.budgetProblems ++ d.pairProblems ++ d.gapProblems

def accept (d : Design) : Bool := d.problems.isEmpty

/-- SPEC: a choice has the right size and every group is on budget. -/
def OnBudget (d : Design) (x : Bits) : Prop :=
  x.length = d.size ∧ ∀ k, groupWeight d.group k x = d.budget k

/-- The state with amplitude `a` on the starting choice and zero elsewhere. -/
def startState {A : Type} [Amp A] (d : Design) (a : A) : State A :=
  fun x => if x = d.start then a else 0

/-- SPEC: what an accepted design guarantees. -/
structure Certified (d : Design) : Prop where
  /-- The starting choice is on budget. -/
  start_ok : d.OnBudget d.start
  /-- Every circuit built from these pairs keeps every group on budget. -/
  safe : ∀ {A : Type} [Amp A] (a : A) (circuit : List (Gate A)),
    (∀ g ∈ circuit, UsesOnly d.pairs g) →
    GroupFeasible d.group d.budget (run circuit (d.startState a))
  /-- Swaps can turn the starting choice into any other on-budget choice. -/
  reaches : ∀ y, d.OnBudget y → Reach d.pairs d.start y

end Design

/-- A group that no position belongs to has count zero. -/
theorem weightOn_none (p : Nat → Bool) (x : Bits) (h : ∀ m, m < x.length → p m = false) :
    weightOn p x = 0 := by
  induction x generalizing p with
  | nil => rfl
  | cons b rest ih =>
    simp only [weightOn]
    rw [ih (fun m => p (m + 1)) (fun m hm => h (m + 1) (by simpa using hm))]
    simp [h 0 (by simp)]

namespace Design

/-- If the judge accepts a design, everything in `Certified` holds. -/
theorem accept_certified {d : Design} (h : d.accept = true) : d.Certified := by
  simp only [accept, problems, List.isEmpty_iff, List.append_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨hgroups, hlen⟩, hbudget⟩, hpairs⟩, hgap⟩ := h
  have hlen : d.start.length = d.size := by
    unfold lengthProblems at hlen
    split at hlen
    · assumption
    · contradiction
  have hpairs : check d.size d.group d.pairs = none := by
    unfold pairProblems at hpairs
    split at hpairs
    · assumption
    · contradiction
  have hgap : findGap d.size d.group d.pairs = none := by
    unfold gapProblems at hgap
    split at hgap
    · assumption
    · contradiction
  have hstart : d.OnBudget d.start := by
    refine ⟨hlen, fun k => ?_⟩
    by_cases hk : k < d.budgets.length
    · simp only [budgetProblems, List.map_eq_nil_iff, List.filter_eq_nil_iff] at hbudget
      simpa using hbudget k (List.mem_range.mpr hk)
    · have hb : d.budget k = 0 := by
        simp [budget, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk)]
      rw [hb]
      apply weightOn_none
      intro m hm
      have hm' : m < d.groups.length := by rw [hlen] at hm; exact hm
      simp only [groupProblems, List.map_eq_nil_iff, List.filter_eq_nil_iff] at hgroups
      have hlt := hgroups d.groups[m] (List.getElem_mem hm')
      simp at hlt
      have : d.group m = d.groups[m] := by
        simp [group, List.getD_eq_getElem?_getD, hm']
      simp [this]
      omega
  refine ⟨hstart, ?_, ?_⟩
  · intro A _ a circuit huses
    apply check_sound d.size d.group d.budget d.pairs hpairs circuit huses
    intro x ⟨k, hk⟩
    unfold startState
    split
    · rename_i hx
      subst hx
      exact absurd (hstart.2 k) hk
    · rfl
  · intro y hy
    exact checks_reach d.size d.group d.budget d.pairs hpairs hgap d.start y
      hstart.1 hy.1 hstart.2 hy.2

#print axioms accept_certified

/-- An accepted design also stays on budget from any other on-budget state, such as an
equal mix of all valid choices. The simulation starts from that mix. -/
theorem accept_safe_from {d : Design} (h : d.accept = true) {A : Type} [Amp A]
    (ψ : State A) (hψ : GroupFeasible d.group d.budget ψ) (circuit : List (Gate A))
    (huses : ∀ g ∈ circuit, UsesOnly d.pairs g) :
    GroupFeasible d.group d.budget (run circuit ψ) := by
  simp only [accept, problems, List.isEmpty_iff, List.append_eq_nil_iff] at h
  have hpairs : check d.size d.group d.pairs = none := by
    have := h.1.2
    unfold pairProblems at this
    split at this
    · assumption
    · contradiction
  exact check_sound d.size d.group d.budget d.pairs hpairs circuit huses ψ hψ

/-! ## Example -/

/-- Pick 2 of 4 tech assets and 1 of 3 energy assets. -/
def sectorDesign : Design where
  groups := [0, 0, 0, 0, 1, 1, 1]
  budgets := [2, 1]
  start := [true, true, false, false, true, false, false]
  pairs := [(0, 1), (1, 2), (2, 3), (4, 5), (5, 6)]

theorem sectorDesign_certified : sectorDesign.Certified :=
  accept_certified (by decide)

end Design
