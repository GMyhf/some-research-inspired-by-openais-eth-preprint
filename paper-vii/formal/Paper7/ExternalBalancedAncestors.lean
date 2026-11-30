import Paper7.ExternalBalancedHomogeneous

/-! Read only the ancestors of the requested output in the original shared
register circuit. An unused gate can have arbitrary degree. Its inert slot
retains the register addresses of every surviving edge. -/

noncomputable section

namespace Paper7.BalancedFactors.Profiles.Syntactic.Output

open SharedCircuit Finset MvPolynomial
open scoped Classical BigOperators

variable {I G K : Type} [Field K]

def parents {n : ℕ} : ArithGate I K n → Finset (Fin n)
  | .input _ | .constant _ => ∅
  | .add i j | .sub i j | .mul i j => {i,j}
  | .oneMinus i => {i}

def prior {n : ℕ} (g : ArithGate I K n) (requested : Finset (Fin (n+1))) : Finset (Fin n) :=
  univ.filter fun i => i.succ ∈ requested ∨ 0 ∈ requested ∧ i ∈ parents g

omit [Field K] in
@[simp] theorem mem_prior {n : ℕ} (g : ArithGate I K n) (Q : Finset (Fin (n+1))) (i : Fin n) :
    i ∈ prior g Q ↔ i.succ ∈ Q ∨ 0 ∈ Q ∧ i ∈ parents g := by simp [prior]

def trim : {n : ℕ} → SLP I K n → Finset (Fin n) → SLP I K n
  | _,.empty,_ => .empty
  | _,.push P g,Q => .push (trim P (prior g Q)) (if 0 ∈ Q then g else .constant 0)

def active : {n : ℕ} → SLP I K n → Finset (Fin n) → Fin n → Prop
  | _,.empty,_ => Fin.elim0
  | _,.push P g,Q => Fin.cases (0 ∈ Q) (active P (prior g Q))

def used {n : ℕ} (P : SLP I K n) (Q : Finset (Fin n)) := univ.filter (active P Q)

def typedThrough (x : I → Poly G K) : {n : ℕ} → SLP I K n → Finset (Fin n) → (Fin n → ℕ) → Prop
  | _,.empty,_,_ => True
  | _,.push P g,Q,k => typedThrough x P (prior g Q) (fun i => k i.succ) ∧
      (0 ∈ Q → gate x (fun i => k i.succ) (k 0) g)

theorem reads_parents (x : I → Poly G K) {n : ℕ} (g : ArithGate I K n)
    (a b : Fin n → Poly G K) (agree : ∀ i ∈ parents g, a i = b i) :
    ArithGate.interpret x (g.mapConstants C) a = ArithGate.interpret x (g.mapConstants C) b := by
  cases g with
  | input _ | constant _ => rfl
  | add i j => exact congrArg₂ (· + ·) (agree i (by simp [parents])) (agree j (by simp [parents]))
  | sub i j => exact congrArg₂ (· - ·) (agree i (by simp [parents])) (agree j (by simp [parents]))
  | mul i j => exact congrArg₂ (· * ·) (agree i (by simp [parents])) (agree j (by simp [parents]))
  | oneMinus i => exact congrArg (1 - ·) (agree i (by simp [parents]))

theorem trim_value {n : ℕ} (P : SLP I K n) (x : I → Poly G K) :
    ∀ (Q : Finset (Fin n)) (i : Fin n), i ∈ Q → values (trim P Q) x i = values P x i := by
  induction P with
  | empty => intro _ i; exact i.elim0
  | @push n P g ih =>
    intro Q i
    cases i using Fin.cases with
    | zero =>
      intro hi
      change ArithGate.interpret x ((if 0 ∈ Q then g else .constant 0).mapConstants C)
        (values (trim P (prior g Q)) x) = _
      rw [if_pos hi]
      exact reads_parents x g _ _ (fun j hj => ih _ j ((mem_prior g Q j).2 (.inr ⟨hi,hj⟩)))
    | succ i => exact fun hi => ih _ i ((mem_prior g Q i).2 (.inl hi))

theorem dead_zero {n : ℕ} (P : SLP I K n) (x : I → Poly G K) :
    ∀ (Q : Finset (Fin n)) (i : Fin n), ¬active P Q i → values (trim P Q) x i = 0 := by
  induction P with
  | empty => intro _ i; exact i.elim0
  | @push n P g ih =>
    intro Q i
    cases i using Fin.cases with
    | zero =>
      intro inactive
      change 0 ∉ Q at inactive
      change ArithGate.interpret x ((if 0 ∈ Q then g else .constant 0).mapConstants C) _ = 0
      simp [inactive,ArithGate.mapConstants,ArithGate.interpret]
    | succ i => exact ih _ i

theorem typed_trim {n : ℕ} (P : SLP I K n) (x : I → Poly G K) :
    ∀ (Q : Finset (Fin n)) (k : Fin n → ℕ), typedThrough x P Q k → typed x (trim P Q) k := by
  induction P with
  | empty => intros; trivial
  | @push n P g ih =>
    intro Q k valid
    refine ⟨ih (prior g Q) _ valid.1,?_⟩
    change gate x (fun i => k i.succ) (k 0) (if 0 ∈ Q then g else .constant 0)
    split
    · exact valid.2 ‹_›
    · exact Or.inl rfl

/-- The exact cost counts distinct original live registers, including their
leaves. Repeated uses of an address do not add another register. -/
theorem through_count {n d : ℕ} (P : SLP I K n) (x : I → Poly G K) (out : Fin n)
    (hd : 2 ≤ d) (k : Fin n → ℕ) (valid : typedThrough x P {out} k) :
    ∑ j, Gates.count (trim P {out}) x out hd j ≤ (used P {out}).card := by
  apply Gates.homogeneous_total_on (trim P {out}) x out hd k
    (values_homogeneous x _ k (typed_trim P x {out} k valid))
  intro j i retained
  apply mem_filter.mpr
  refine ⟨mem_univ i,?_⟩
  by_contra dead
  have nz := (mem_filter.mp retained).2.1
  apply nz
  simp only [factor,dead_zero P x {out} i dead,map_zero]

#print axioms trim_value
#print axioms dead_zero
#print axioms typed_trim
#print axioms through_count

end Paper7.BalancedFactors.Profiles.Syntactic.Output
