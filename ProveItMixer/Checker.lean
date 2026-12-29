import ProveItMixer.Groups

/-!
# A verified checker for swap pairs

`check` reads a list of swap pairs and returns `none` if it finds no problem, or
the first problem it finds. `check_sound` proves that `none` can be trusted.
-/

/-- Reasons to reject a pair. -/
inductive Issue where
  | outOfRange (i j : Nat)
  | samePosition (i : Nat)
  | crossGroup (i j : Nat)
  deriving Repr, DecidableEq

/-- Check one pair on `n` positions. -/
def checkPair (n : Nat) (group : Nat → Nat) (i j : Nat) : Option Issue :=
  if n ≤ i ∨ n ≤ j then some (.outOfRange i j)
  else if i = j then some (.samePosition i)
  else if group i ≠ group j then some (.crossGroup i j)
  else none

/-- Check every pair and report the first problem. -/
def check (n : Nat) (group : Nat → Nat) : List (Nat × Nat) → Option Issue
  | [] => none
  | (i, j) :: rest =>
    match checkPair n group i j with
    | some issue => some issue
    | none => check n group rest

/-- SPEC: what a good pair is. -/
def GoodPair (n : Nat) (group : Nat → Nat) (i j : Nat) : Prop :=
  i < n ∧ j < n ∧ i ≠ j ∧ group i = group j

/-- SPEC: a gate only uses pairs from the list. Cost gates are always fine. -/
def UsesOnly {A : Type} (pairs : List (Nat × Nat)) : Gate A → Prop
  | .cost _ => True
  | .xy i j _ _ => (i, j) ∈ pairs

theorem checkPair_none_iff (n : Nat) (group : Nat → Nat) (i j : Nat) :
    checkPair n group i j = none ↔ GoodPair n group i j := by
  unfold checkPair GoodPair
  constructor
  · intro h
    split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · contradiction
        · rename_i hrange hne hgroup
          exact ⟨by omega, by omega, hne, Decidable.not_not.mp hgroup⟩
  · intro ⟨hi, hj, hne, hgroup⟩
    have hrange : ¬(n ≤ i ∨ n ≤ j) := by omega
    simp [hrange, hne, hgroup]

/-- The checker accepts a list exactly when every pair in it is good. -/
theorem check_none_iff (n : Nat) (group : Nat → Nat) (pairs : List (Nat × Nat)) :
    check n group pairs = none ↔ ∀ i j, (i, j) ∈ pairs → GoodPair n group i j := by
  induction pairs with
  | nil => simp [check]
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    unfold check
    split
    · rename_i issue hissue
      constructor
      · intro h
        contradiction
      · intro h
        have hnone := (checkPair_none_iff n group a b).mpr (h a b List.mem_cons_self)
        rw [hnone] at hissue
        contradiction
    · rename_i hnone
      have hgood := (checkPair_none_iff n group a b).mp hnone
      rw [ih]
      constructor
      · intro h i j hmem
        cases hmem with
        | head => exact hgood
        | tail _ hrest => exact h i j hrest
      · intro h i j hrest
        exact h i j (List.mem_cons_of_mem _ hrest)

/-- If the checker finds no problem, every circuit built from those pairs keeps
every group on budget, whatever its depth, order and angles. -/
theorem check_sound {A : Type} [Amp A] (n : Nat) (group budget : Nat → Nat)
    (pairs : List (Nat × Nat)) (hcheck : check n group pairs = none)
    (circuit : List (Gate A)) (huses : ∀ g ∈ circuit, UsesOnly pairs g)
    (ψ : State A) (h : GroupFeasible group budget ψ) :
    GroupFeasible group budget (run circuit ψ) := by
  apply qaoa_groupFeasible group budget circuit ψ _ h
  intro g hg
  have hu := huses g hg
  cases g with
  | cost phase => trivial
  | xy i j c s =>
    have hgood := (check_none_iff n group pairs).mp hcheck i j hu
    exact hgood.2.2.2

#print axioms check_sound

/-! ## Examples: 7 assets, 4 tech and 3 energy -/

#eval check 7 sector [(0, 1), (1, 2), (2, 3), (4, 5), (5, 6)]
#eval check 7 sector [(0, 1), (3, 4)]
#eval check 7 sector [(0, 1), (3, 9)]

theorem sector_pairs_accepted :
    check 7 sector [(0, 1), (1, 2), (2, 3), (4, 5), (5, 6)] = none := by decide

theorem cross_pair_reported :
    check 7 sector [(0, 1), (3, 4)] = some (.crossGroup 3 4) := by decide

/-- Swapping a position with itself is reported. -/
theorem self_swap_reported : check 7 sector [(2, 2)] = some (.samePosition 2) := by
  rw [check, checkPair]; simp

/-- An empty list passes. -/
theorem empty_accepted : check 7 sector [] = none := by
  rw [check]
