import ProveItMixer.Checker

/-!
# Reachability

Safe choices might not be enough: a mixer with no swaps is safe but useless. This file proves
that if every group is one connected cluster, swaps can turn any valid choice
into any other valid choice.
-/

/-- `y` can be reached from `x` by a series of listed swaps. -/
inductive Reach (pairs : List (Nat × Nat)) : Bits → Bits → Prop where
  | refl (x : Bits) : Reach pairs x x
  | step {x y : Bits} (i j : Nat) (hmem : (i, j) ∈ pairs)
      (hrest : Reach pairs (swap i j x) y) : Reach pairs x y

/-- Positions `i` and `j` are joined by a path of listed pairs. -/
inductive Linked (pairs : List (Nat × Nat)) : Nat → Nat → Prop where
  | refl (i : Nat) : Linked pairs i i
  | step {i j k : Nat} (hedge : (i, j) ∈ pairs ∨ (j, i) ∈ pairs)
      (hrest : Linked pairs j k) : Linked pairs i k

/-- SPEC: every group is one connected cluster. -/
def Connected (n : Nat) (group : Nat → Nat) (pairs : List (Nat × Nat)) : Prop :=
  ∀ i j, i < n → j < n → group i = group j → Linked pairs i j

theorem Reach.trans {pairs : List (Nat × Nat)} {x y z : Bits}
    (h1 : Reach pairs x y) (h2 : Reach pairs y z) : Reach pairs x z := by
  induction h1 with
  | refl => exact h2
  | step i j hmem _ ih => exact .step i j hmem (ih h2)

theorem Linked.trans {pairs : List (Nat × Nat)} {i j k : Nat}
    (h1 : Linked pairs i j) (h2 : Linked pairs j k) : Linked pairs i k := by
  induction h1 with
  | refl => exact h2
  | step hedge _ ih => exact .step hedge (ih h2)

/-! ## Facts about `swap` -/

theorem swap_length (i j : Nat) (x : Bits) : (swap i j x).length = x.length := by
  unfold swap
  split <;> simp

/-- What `swap` does at each position. -/
theorem swap_getD (i j m : Nat) (x : Bits) (hi : i < x.length) (hj : j < x.length) :
    (swap i j x).getD m false =
      if m = j then x.getD i false
      else if m = i then x.getD j false
      else x.getD m false := by
  unfold swap
  rw [ite_eq_left ⟨hi, hj⟩]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
  by_cases h1 : m = j
  · subst h1; simp [hj]
  · by_cases h2 : m = i
    · subst h2; simp [hi, h1, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- Two bitstrings are equal if they agree at every position. -/
theorem bits_ext {x y : Bits} (hlen : x.length = y.length)
    (h : ∀ m, m < x.length → x.getD m false = y.getD m false) : x = y := by
  apply List.ext_getElem hlen
  intro m h1 h2
  have := h m h1
  simpa [List.getD_eq_getElem?_getD, h1, h2] using this

theorem swap_comm (i j : Nat) (x : Bits) (hi : i < x.length) (hj : j < x.length) :
    swap i j x = swap j i x := by
  apply bits_ext (by simp [swap_length])
  intro m _
  rw [swap_getD i j m x hi hj, swap_getD j i m x hj hi]
  by_cases h1 : m = j <;> by_cases h2 : m = i <;> simp_all

theorem swap_self (i : Nat) (x : Bits) : swap i i x = x := by
  by_cases hi : i < x.length
  · apply bits_ext (swap_length i i x)
    intro m _
    rw [swap_getD i i m x hi hi]
    by_cases h : m = i <;> simp_all
  · simp [swap, hi]

/-- The main method: to exchange `i` and `k`, go through `j` and then undo the detour. -/
theorem swap_detour (i j k : Nat) (x : Bits) (hi : i < x.length) (hj : j < x.length)
    (hk : k < x.length) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    swap i j (swap j k (swap i j x)) = swap i k x := by
  have l1 := swap_length i j x
  have l2 := swap_length j k (swap i j x)
  apply bits_ext (by simp [swap_length])
  intro m _
  rw [swap_getD i j _ _ (by omega) (by omega)]
  simp only [swap_getD j k _ (swap i j x) (by omega) (by omega),
    swap_getD i j _ x hi hj, swap_getD i k _ x hi hk]
  by_cases h1 : m = i <;> by_cases h2 : m = j <;> by_cases h3 : m = k <;> simp_all
  all_goals simp_all [Ne.symm hjk, Ne.symm hik]

/-! linked positions can be exchanged -/

theorem reach_edge {pairs : List (Nat × Nat)} {i j : Nat} (x : Bits)
    (hi : i < x.length) (hj : j < x.length)
    (hedge : (i, j) ∈ pairs ∨ (j, i) ∈ pairs) : Reach pairs x (swap i j x) := by
  cases hedge with
  | inl h => exact .step i j h (.refl _)
  | inr h =>
    rw [swap_comm i j x hi hj]
    exact .step j i h (.refl _)

theorem reach_swap {pairs : List (Nat × Nat)} {n i k : Nat}
    (hrange : ∀ a b, (a, b) ∈ pairs → a < n ∧ b < n) (h : Linked pairs i k) :
    ∀ x : Bits, x.length = n → i < n → k < n → Reach pairs x (swap i k x) := by
  induction h with
  | refl i => intro x _ _ _; rw [swap_self]; exact .refl x
  | @step i j k hedge _ ih =>
    intro x hx hi hk
    have hj : j < n := by
      cases hedge with
      | inl h => exact (hrange _ _ h).2
      | inr h => exact (hrange _ _ h).1
    by_cases hij : i = j
    · subst hij; exact ih x hx hi hk
    by_cases hik : i = k
    · subst hik; rw [swap_self]; exact .refl x
    by_cases hjk : j = k
    · subst hjk; exact reach_edge x (by omega) (by omega) hedge
    have l1 := swap_length i j x
    have l2 := swap_length j k (swap i j x)
    rw [← swap_detour i j k x (by omega) (by omega) (by omega) hij hjk hik]
    exact (reach_edge x (by omega) (by omega) hedge).trans
      ((ih _ (by omega) hj hk).trans
        (reach_edge _ (by omega) (by omega) hedge))

/-! if two choices differ, a helpful exchange exists -/

theorem weightOn_le (p : Nat → Bool) (x y : Bits) (hlen : x.length = y.length)
    (h : ∀ m, p m = true → y.getD m false = true → x.getD m false = true) :
    weightOn p y ≤ weightOn p x := by
  induction x generalizing y p with
  | nil => cases y with
    | nil => simp
    | cons b t => simp at hlen
  | cons a s ih => cases y with
    | nil => simp at hlen
    | cons b t =>
      have h0 := h 0
      have := ih (fun m => p (m + 1)) t (by simpa using hlen)
        (fun m hp hy => by simpa using h (m + 1) hp (by simpa using hy))
      simp only [weightOn]
      cases hp : p 0 <;> cases a <;> cases b <;> simp_all <;> omega

theorem weightOn_lt (p : Nat → Bool) (x y : Bits) (i : Nat) (hlen : x.length = y.length)
    (h : ∀ m, p m = true → y.getD m false = true → x.getD m false = true)
    (hp : p i = true) (hx : x.getD i false = true) (hy : y.getD i false = false) :
    weightOn p y < weightOn p x := by
  have hi : i < x.length := by
    apply Decidable.byContradiction
    intro hc
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hc)] at hx
  have h1 := weightOn_set p x i false hi
  have h2 := weightOn_le p (x.set i false) y (by simpa using hlen) (by
    intro m hpm hym
    have hmi : i ≠ m := by
      intro hc; subst hc; rw [hy] at hym; contradiction
    have := h m hpm hym
    simpa [List.getD_eq_getElem?_getD, List.getElem?_set_ne hmi] using this)
  rw [hx] at h1
  simp [hp] at h1
  omega

/-- If `x` has an extra one at `i`, some position in the same group is missing one. -/
theorem exists_partner (group : Nat → Nat) (x y : Bits) (i : Nat)
    (hlen : x.length = y.length)
    (hw : groupWeight group (group i) x = groupWeight group (group i) y)
    (hx : x.getD i false = true) (hy : y.getD i false = false) :
    ∃ j, group j = group i ∧ x.getD j false = false ∧ y.getD j false = true := by
  apply Classical.byContradiction
  intro hnone
  have := weightOn_lt (fun m => group m == group i) x y i hlen (by
    intro m hm hym
    cases hxm : x.getD m false with
    | true => rfl
    | false => exact absurd ⟨m, by simpa using hm, hxm, hym⟩ hnone) (by simp) hx hy
  unfold groupWeight at hw
  omega

/-! fix positions one at a time -/

theorem lt_of_getD_true {x : Bits} {j : Nat} (h : x.getD j false = true) : j < x.length := by
  apply Decidable.byContradiction
  intro hc
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hc)] at h

theorem reach_from_prefix {n : Nat} {group : Nat → Nat} {pairs : List (Nat × Nat)}
    (hrange : ∀ a b, (a, b) ∈ pairs → a < n ∧ b < n) (hconn : Connected n group pairs)
    (y : Bits) (hy : y.length = n) (left : Nat) :
    ∀ (m : Nat) (x : Bits), m + left = n → x.length = n →
      (∀ k, groupWeight group k x = groupWeight group k y) →
      (∀ q, q < m → x.getD q false = y.getD q false) → Reach pairs x y := by
  induction left with
  | zero =>
    intro m x hm hx _ hagree
    rw [bits_ext (by omega) (fun q hq => hagree q (by omega))]
    exact .refl y
  | succ left ih =>
    intro m x hm hx hw hagree
    by_cases hsame : x.getD m false = y.getD m false
    · apply ih (m + 1) x (by omega) hx hw
      intro q hq
      by_cases hqm : q = m
      · subst hqm; exact hsame
      · exact hagree q (by omega)
    · have hj : ∃ j, j < n ∧ group j = group m ∧ x.getD j false = y.getD m false ∧
          x.getD j false ≠ y.getD j false := by
        cases hxm : x.getD m false with
        | true =>
          have hym : y.getD m false = false := by
            cases h : y.getD m false <;> simp_all
          obtain ⟨j, hg, h1, h2⟩ := exists_partner group x y m (by omega) (hw _) hxm hym
          exact ⟨j, by have := lt_of_getD_true h2; omega, hg, by rw [h1, hym], by rw [h1, h2]; simp⟩
        | false =>
          have hym : y.getD m false = true := by
            cases h : y.getD m false <;> simp_all
          obtain ⟨j, hg, h1, h2⟩ := exists_partner group y x m (by omega) (hw _).symm hym hxm
          exact ⟨j, by have := lt_of_getD_true h2; omega, hg, by rw [h2, hym], by rw [h1, h2]; simp⟩
      obtain ⟨j, hjn, hg, hval, hdiff⟩ := hj
      have hjm : m < j := by
        apply Decidable.byContradiction
        intro hc
        by_cases hjeq : j = m
        · subst hjeq; exact hsame hval
        · exact hdiff (hagree j (by omega))
      refine (reach_swap hrange (hconn m j (by omega) hjn hg.symm) x hx (by omega) hjn).trans ?_
      apply ih (m + 1) (swap m j x) (by omega) (by rw [swap_length]; exact hx)
      · intro k
        rw [groupWeight_swap group k m j x hg.symm]
        exact hw k
      · intro q hq
        rw [swap_getD m j q x (by omega) (by omega)]
        by_cases hqm : q = m
        · subst hqm
          rw [ite_eq_right (by omega), ite_eq_left rfl]
          exact hval
        · rw [ite_eq_right (by omega), ite_eq_right hqm]
          exact hagree q (by omega)

/-- If every group is connected, swaps can turn any choice into any other choice
with the same group counts. -/
theorem connected_reach {n : Nat} {group : Nat → Nat} {pairs : List (Nat × Nat)}
    (hrange : ∀ a b, (a, b) ∈ pairs → a < n ∧ b < n) (hconn : Connected n group pairs)
    (x y : Bits) (hx : x.length = n) (hy : y.length = n)
    (hw : ∀ k, groupWeight group k x = groupWeight group k y) : Reach pairs x y :=
  reach_from_prefix hrange hconn y hy n 0 x (by omega) hx hw (by intro q hq; omega)

/-! A checker for connectivity -/

/-- Add every position that shares a pair with the cluster. -/
def grow : List (Nat × Nat) → List Nat → List Nat
  | [], cluster => cluster
  | (a, b) :: rest, cluster =>
    if a ∈ cluster ∧ b ∉ cluster then grow rest (b :: cluster)
    else if b ∈ cluster ∧ a ∉ cluster then grow rest (a :: cluster)
    else grow rest cluster

def growTimes (pairs : List (Nat × Nat)) : Nat → List Nat → List Nat
  | 0, cluster => cluster
  | t + 1, cluster => growTimes pairs t (grow pairs cluster)

/-- Find two positions in the same group with no path between them. -/
def findGap (n : Nat) (group : Nat → Nat) (pairs : List (Nat × Nat)) : Option (Nat × Nat) :=
  ((List.range n).flatMap fun i => (List.range n).map fun j => (i, j)).find? fun (i, j) =>
    group i == group j && !(growTimes pairs n [i]).contains j

theorem grow_linked (all : List (Nat × Nat)) (i : Nat) (pairs : List (Nat × Nat)) :
    ∀ cluster : List Nat, (∀ p ∈ pairs, p ∈ all) → (∀ j ∈ cluster, Linked all i j) →
      ∀ j ∈ grow pairs cluster, Linked all i j := by
  induction pairs with
  | nil => intro cluster _ h; exact h
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    intro cluster hsub h
    have hab : (a, b) ∈ all := hsub _ List.mem_cons_self
    have hrest : ∀ p ∈ rest, p ∈ all := fun p hp => hsub p (List.mem_cons_of_mem _ hp)
    unfold grow
    split
    · rename_i hc
      apply ih _ hrest
      intro j hj
      cases hj with
      | head => exact (h a hc.1).trans (.step (.inl hab) (.refl _))
      | tail _ hj => exact h j hj
    · split
      · rename_i hc
        apply ih _ hrest
        intro j hj
        cases hj with
        | head => exact (h b hc.1).trans (.step (.inr hab) (.refl _))
        | tail _ hj => exact h j hj
      · exact ih _ hrest h

theorem growTimes_linked (pairs : List (Nat × Nat)) (i t : Nat) :
    ∀ cluster : List Nat, (∀ j ∈ cluster, Linked pairs i j) →
      ∀ j ∈ growTimes pairs t cluster, Linked pairs i j := by
  induction t with
  | zero => intro cluster h; exact h
  | succ t ih =>
    intro cluster h
    exact ih _ (grow_linked pairs i pairs cluster (fun _ hp => hp) h)

theorem findGap_sound (n : Nat) (group : Nat → Nat) (pairs : List (Nat × Nat))
    (h : findGap n group pairs = none) : Connected n group pairs := by
  intro i j hi hj hg
  unfold findGap at h
  rw [List.find?_eq_none] at h
  have := h (i, j) (by simp [List.mem_flatMap, hi, hj])
  simp [hg] at this
  exact growTimes_linked pairs i n [i] (by
    intro m hm
    rw [List.mem_singleton.mp hm]
    exact .refl i) j this

/-- If both checks pass, swaps can turn any on-budget choice into any other. -/
theorem checks_reach (n : Nat) (group budget : Nat → Nat) (pairs : List (Nat × Nat))
    (hcheck : check n group pairs = none) (hgap : findGap n group pairs = none)
    (x y : Bits) (hx : x.length = n) (hy : y.length = n)
    (hbx : ∀ k, groupWeight group k x = budget k)
    (hby : ∀ k, groupWeight group k y = budget k) : Reach pairs x y := by
  have hgood := (check_none_iff n group pairs).mp hcheck
  exact connected_reach (fun a b hab => ⟨(hgood a b hab).1, (hgood a b hab).2.1⟩)
    (findGap_sound n group pairs hgap) x y hx hy (fun k => by rw [hbx k, hby k])

#print axioms checks_reach

/-! ## When a choice cannot be reached -/

/-- Swaps inside groups never change a group's count, however many are used. -/
theorem reach_groupWeight (group : Nat → Nat) (pairs : List (Nat × Nat))
    (hsame : ∀ a b, (a, b) ∈ pairs → group a = group b) {x y : Bits}
    (h : Reach pairs x y) (k : Nat) : groupWeight group k x = groupWeight group k y := by
  induction h with
  | refl => rfl
  | step i j hmem _ ih => rw [← ih, groupWeight_swap group k i j _ (hsame i j hmem)]

/-! ## Examples -/

#eval findGap 7 sector [(0, 1), (1, 2), (2, 3), (4, 5), (5, 6)]
#eval findGap 7 sector [(0, 1), (2, 3), (4, 5), (5, 6)]
#eval findGap 7 sector []

def sectorPairs : List (Nat × Nat) := [(0, 1), (1, 2), (2, 3), (4, 5), (5, 6)]

/-- With these pairs, any choice of 2 tech and 1 energy asset reaches any other. -/
theorem sector_all_reachable (x y : Bits) (hx : x.length = 7) (hy : y.length = 7)
    (hbx : ∀ k, groupWeight sector k x = sectorBudget k)
    (hby : ∀ k, groupWeight sector k y = sectorBudget k) : Reach sectorPairs x y :=
  checks_reach 7 sector sectorBudget sectorPairs (by decide) (by decide) x y hx hy hbx hby

/-- The puzzle: 1100 reaches 0101 using only neighbouring swaps. -/
theorem puzzle : Reach [(0, 1), (1, 2), (2, 3)]
    [true, true, false, false] [false, true, false, true] :=
  .step 1 2 (by decide) <|   -- 1010
  .step 0 1 (by decide) <|   -- 0110
  .step 2 3 (by decide) <|   -- 0101
  .refl _

/-- Without the pair 1-2, 1010 can never reach 1100. -/
theorem no_bridge : ¬ Reach [(0, 1), (2, 3)]
    [true, false, true, false] [true, true, false, false] := by
  intro h
  have := reach_groupWeight (fun n => n / 2) _ (by
    intro a b hab
    simp at hab
    omega) h 0
  revert this
  decide
