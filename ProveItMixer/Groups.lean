import ProveItMixer.Basic

/-!
# Group budgets

Each position belongs to a group (a asset sector such as tech or energy) and each group has its
own budget. A swap is safe when both of its positions are in the same group.
-/

/-- Count the ones at the positions selected by `p`. -/
def weightOn (p : Nat → Bool) : Bits → Nat
  | [] => 0
  | b :: rest => (if p 0 then b.toNat else 0) + weightOn (fun n => p (n + 1)) rest

/-- Count the ones in group `k`. -/
def groupWeight (group : Nat → Nat) (k : Nat) (x : Bits) : Nat :=
  weightOn (fun n => group n == k) x

/-- SPEC: a bitstring that breaks any group's budget has amplitude zero. -/
def GroupFeasible {A : Type} [Amp A] (group budget : Nat → Nat) (ψ : State A) : Prop :=
  ∀ x, (∃ k, groupWeight group k x ≠ budget k) → ψ x = 0

/-- A gate is allowed if it never swaps across two groups. -/
def Allowed {A : Type} (group : Nat → Nat) : Gate A → Prop
  | .cost _ => True
  | .xy i j _ _ => group i = group j

theorem weightOn_set (p : Nat → Bool) (x : Bits) (i : Nat) (b : Bool) (h : i < x.length) :
    weightOn p (x.set i b) + (if p i then (x.getD i false).toNat else 0)
      = weightOn p x + (if p i then b.toNat else 0) := by
  induction x generalizing i p with
  | nil => simp at h
  | cons a rest ih =>
    cases i with
    | zero => simp [weightOn]; omega
    | succ k =>
      have := ih (fun n => p (n + 1)) k (by simpa using h)
      simp [weightOn] at this ⊢
      omega

theorem weightOn_swap (p : Nat → Bool) (i j : Nat) (x : Bits) (hp : p i = p j) :
    weightOn p (swap i j x) = weightOn p x := by
  unfold swap
  split
  · rename_i h
    have h1 := weightOn_set p x i (x.getD j false) h.1
    have h2 := weightOn_set p (x.set i (x.getD j false)) j (x.getD i false) (by simpa using h.2)
    have h3 : (x.set i (x.getD j false)).getD j false = x.getD j false := by
      by_cases hij : i = j
      · subst hij
        simp [List.getD, h.1]
      · simp [List.getD, List.getElem?_set_ne hij]
    rw [h3] at h2
    rw [hp] at h1
    omega
  · rfl

theorem groupWeight_swap (group : Nat → Nat) (k i j : Nat) (x : Bits)
    (hg : group i = group j) :
    groupWeight group k (swap i j x) = groupWeight group k x :=
  weightOn_swap _ i j x (by simp [hg])

theorem gate_groupFeasible {A : Type} [Amp A] (group budget : Nat → Nat) (g : Gate A)
    (ψ : State A) (hg : Allowed group g) (h : GroupFeasible group budget ψ) :
    GroupFeasible group budget (apply g ψ) := by
  intro x hx
  cases g with
  | cost phase => simp only [apply]; rw [h x hx, Amp.mul_zero]
  | xy i j c s =>
    simp only [apply]
    split
    · exact h x hx
    · obtain ⟨k, hk⟩ := hx
      have hs : ψ (swap i j x) = 0 :=
        h _ ⟨k, by rw [groupWeight_swap group k i j x hg]; exact hk⟩
      rw [h x ⟨k, hk⟩, hs, Amp.mul_zero, Amp.mul_zero, Amp.add_zero]

/-- Any circuit of allowed gates keeps every group on budget. -/
theorem qaoa_groupFeasible {A : Type} [Amp A] (group budget : Nat → Nat)
    (circuit : List (Gate A)) (ψ : State A)
    (hc : ∀ g ∈ circuit, Allowed group g) (h : GroupFeasible group budget ψ) :
    GroupFeasible group budget (run circuit ψ) := by
  induction circuit generalizing ψ with
  | nil => exact h
  | cons g rest ih =>
    exact ih (apply g ψ) (fun g' hg' => hc g' (List.mem_cons_of_mem g hg'))
      (gate_groupFeasible group budget g ψ (hc g List.mem_cons_self) h)

#print axioms qaoa_groupFeasible

/-! ## An Example: try and pick 2 of 4 tech assets and 1 of 3 energy assets -/

/-- Positions 0 to 3 are tech (group 0). The rest are energy (group 1). -/
def sector (n : Nat) : Nat := if n < 4 then 0 else 1

def sectorBudget : Nat → Nat
  | 0 => 2
  | 1 => 1
  | _ => 0

/-- 1010100: two tech assets and one energy asset. -/
def valid : Bits := [true, false, true, false, true, false, false]

/-- 1011000: three tech assets and no energy asset. -/
def broken : Bits := [true, false, true, true, false, false, false]

/-- Swapping positions 3 and 4 turns the valid choice into the broken one. -/
theorem cross_swap_breaks : swap 3 4 valid = broken := by decide

/-- The total is unchanged, so the single-budget check from v0.1 misses it. -/
theorem total_unchanged : weight broken = weight valid := by decide

/-- But the tech budget is broken. -/
theorem tech_over_budget : groupWeight sector 0 broken ≠ sectorBudget 0 := by decide

/-- The new rule rejects this gate. -/
theorem cross_swap_rejected (c s : Int) : ¬ Allowed sector (.xy 3 4 c s) := by
  simp [Allowed, sector]

/-- Swapping two tech assets is allowed. -/
theorem same_group_allowed (c s : Int) : Allowed sector (.xy 0 1 c s) := by
  simp [Allowed, sector]

/-- The broken choice also misses the energy budget. -/
theorem energy_under : groupWeight sector 1 broken ≠ sectorBudget 1 := by
  decide
