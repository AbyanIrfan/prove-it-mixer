abbrev Bits := List Bool

/-- What we need from amplitudes. Complex numbers satisfy these laws. -/
class Amp (A : Type) extends Zero A, Add A, Mul A where
  mul_zero : ∀ a : A, a * 0 = 0
  add_zero : ∀ a : A, a + 0 = a

def weight : Bits → Nat
  | [] => 0
  | b :: rest => b.toNat + weight rest

/-- Exchange bits i and j (any pair, not just neighbours). -/
def swap (i j : Nat) (x : Bits) : Bits :=
  if i < x.length ∧ j < x.length then
    (x.set i (x.getD j false)).set j (x.getD i false)
  else x

/-- A quantum state: one amplitude per bitstring. -/
abbrev State (A : Type) := Bits → A

inductive Gate (A : Type) where
  | cost (phase : Bits → A)
  | xy (i j : Nat) (c s : A)

def apply {A : Type} [Amp A] : Gate A → State A → State A
  | .cost phase, ψ => fun x => phase x * ψ x
  | .xy i j c s, ψ => fun x =>
      if x.getD i false = x.getD j false then ψ x
      else c * ψ x + s * ψ (swap i j x)

def run {A : Type} [Amp A] (circuit : List (Gate A)) (ψ : State A) : State A :=
  circuit.foldl (fun φ g => apply g φ) ψ

/-- SPEC: every bitstring off budget has amplitude zero. -/
def Feasible {A : Type} [Amp A] (B : Nat) (ψ : State A) : Prop :=
  ∀ x, weight x ≠ B → ψ x = 0

theorem weight_set (x : Bits) (i : Nat) (b : Bool) (h : i < x.length) :
    weight (x.set i b) + (x.getD i false).toNat = weight x + b.toNat := by
  induction x generalizing i with
  | nil => simp at h
  | cons a rest ih =>
    cases i with
    | zero => simp [weight]; omega
    | succ k =>
      have := ih k (by simpa using h)
      simp [weight] at this ⊢
      omega

theorem weight_swap (i j : Nat) (x : Bits) : weight (swap i j x) = weight x := by
  unfold swap
  split
  · rename_i h
    by_cases hij : i = j
    · subst hij
      have h1 := weight_set x i (x.getD i false) h.1
      have h2 := weight_set (x.set i (x.getD i false)) i (x.getD i false) (by simpa using h.1)
      have h3 : (x.set i (x.getD i false)).getD i false = x.getD i false := by
        simp [List.getD, h.1]
      rw [h3] at h2
      omega
    · have h1 := weight_set x i (x.getD j false) h.1
      have h2 := weight_set (x.set i (x.getD j false)) j (x.getD i false) (by simpa using h.2)
      have h3 : (x.set i (x.getD j false)).getD j false = x.getD j false := by
        simp [List.getD, List.getElem?_set_ne hij]
      rw [h3] at h2
      omega
  · rfl

theorem gate_feasible {A : Type} [Amp A] (B : Nat) (g : Gate A) (ψ : State A)
    (h : Feasible B ψ) : Feasible B (apply g ψ) := by
  intro x hx
  cases g with
  | cost phase => simp only [apply]; rw [h x hx, Amp.mul_zero]
  | xy i j c s =>
    simp only [apply]
    split
    · exact h x hx
    · have hs : ψ (swap i j x) = 0 := h _ (by rw [weight_swap]; exact hx)
      rw [h x hx, hs, Amp.mul_zero, Amp.mul_zero, Amp.add_zero]

theorem qaoa_feasible {A : Type} [Amp A] (B : Nat) (circuit : List (Gate A))
    (ψ : State A) (h : Feasible B ψ) : Feasible B (run circuit ψ) := by
  induction circuit generalizing ψ with
  | nil => exact h
  | cons g rest ih => exact ih (apply g ψ) (gate_feasible B g ψ h)



#print axioms qaoa_feasible

instance : Amp Int where
  mul_zero := Int.mul_zero
  add_zero := Int.add_zero
def start : State Int := fun x => if x = [true, true, false, false] then 1 else 0
def out := run [.xy 1 2 3 4, .xy 0 3 3 4] start
#eval out [true, false, true, false]
#eval out [true, true, true, false]

theorem start_feasible : Feasible 2 start := by
  intro x hx
  unfold start
  split
  · rename_i h
    subst h
    exact absurd rfl hx
  . rfl

theorem out_feasible : Feasible 2 out :=
  qaoa_feasible 2 _ start start_feasible
