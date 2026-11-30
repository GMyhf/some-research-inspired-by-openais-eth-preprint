import Paper7.RationalCircuit
import Mathlib.Tactic.LinearCombination

/-! Shared numerator/denominator compilation for unit divisions in a
commutative ring, including a finite quotient with zero divisors. -/

namespace Paper7.UnitCircuit

open SharedCircuit
open RationalCircuit (Gate Cleared Trace leaf product quotient addition)

variable {I A S : Type*} [CommRing A] [CommRing S]

attribute [local instance] Classical.propDecidable

noncomputable def value (φ : A→+*S) (x : I→A) {n : ℕ} (g : Gate I A n) (old : Fin n→S) : Option S :=
  match g with
  | .input i => some (φ (x i))
  | .constant c => some (φ c)
  | .add i j => some (old i+old j)
  | .sub i j => some (old i-old j)
  | .mul i j => some (old i*old j)
  | .div i j => if IsUnit (old j) then some (old i*Ring.inverse (old j)) else none

noncomputable def evaluate (φ : A→+*S) (x : I→A) : {n : ℕ}→Program (Gate I A) n→Option (Fin n→S)
  | _,.empty => some Fin.elim0
  | _,.push p g => do
    let old ← evaluate φ x p
    let y ← value φ x g old
    pure (Fin.cases y old)

def compile : {n : ℕ}→Program (Gate I A) n→Cleared I A n
  | _,.empty => ⟨1,.push .empty (.constant 1),0,Fin.elim0,Fin.elim0⟩
  | _,.push p (.input i) => leaf (compile p) (.input i)
  | _,.push p (.constant c) => leaf (compile p) (.constant c)
  | _,.push p (.add i j) => addition (compile p) i j false
  | _,.push p (.sub i j) => addition (compile p) i j true
  | _,.push p (.mul i j) => product (compile p) i j
  | _,.push p (.div i j) => quotient (compile p) i j

theorem compile_cost {n : ℕ} (p : Program (Gate I A) n) : (compile p).length ≤ 4*n+1 := by
  induction p with
  | empty => simp [compile]
  | push p g ih => cases g <;> simp only [compile,leaf,addition,product,quotient] <;> omega

private theorem one_value {n : ℕ} (p : Program (Gate I A) n) (x : I→A) :
    (compile p).body.values x (compile p).one = 1 := by
  induction p with
  | empty => rfl
  | push p g ih => cases g <;> exact ih

/-- At every successful execution the compiled denominator is a genuine
numerical unit; cross multiplication works at every old register. -/
theorem cleared_values (φ : A→+*S) (x : I→A) {n : ℕ} (p : Program (Gate I A) n)
    (v : Fin n→S) (h : evaluate φ x p=some v) (i : Fin n) :
    IsUnit (φ ((compile p).body.values x ((compile p).denominator i))) ∧
      φ ((compile p).body.values x ((compile p).numerator i)) =
        v i * φ ((compile p).body.values x ((compile p).denominator i)) := by
  induction p with
  | empty => exact Fin.elim0 i
  | @push n p g ih =>
    cases hp : evaluate φ x p with
    | none => simp [evaluate,hp] at h
    | some old =>
      cases hg : value φ x g old with
      | none => simp [evaluate,hp,hg] at h
      | some y =>
        have he : Fin.cases y old = v := by simpa [evaluate,hp,hg] using h
        subst v
        have ho (j : Fin n) := ih old hp j
        let N (j : Fin n) := φ ((compile p).body.values x ((compile p).numerator j))
        let D (j : Fin n) := φ ((compile p).body.values x ((compile p).denominator j))
        have hd (j : Fin n) : IsUnit (D j) := (ho j).1
        have hn (j : Fin n) : N j=old j*D j := (ho j).2
        cases g with
        | input j =>
          have hy : φ (x j)=y := by simpa [value] using hg
          subst y
          refine Fin.cases ?_ (fun j => ho j) i
          change IsUnit (φ ((compile p).body.values x (compile p).one)) ∧ φ (x j)=φ (x j)*φ ((compile p).body.values x (compile p).one)
          simp [one_value]
        | constant c =>
          have hy : φ c=y := by simpa [value] using hg
          subst y
          refine Fin.cases ?_ (fun j => ho j) i
          change IsUnit (φ ((compile p).body.values x (compile p).one)) ∧ φ c=φ c*φ ((compile p).body.values x (compile p).one)
          simp [one_value]
        | add j k =>
          have hy : old j+old k=y := by simpa [value] using hg
          subst y
          refine Fin.cases ?_ (fun j => ho j) i
          change IsUnit (φ (_*_)) ∧ φ (_*_+_*_)=(old j+old k)*φ (_*_)
          simp only [map_mul,map_add]
          change IsUnit (D j*D k) ∧ N j*D k+N k*D j=(old j+old k)*(D j*D k)
          exact ⟨(hd j).mul (hd k),by rw [hn j,hn k];ring⟩
        | sub j k =>
          have hy : old j-old k=y := by simpa [value] using hg
          subst y
          refine Fin.cases ?_ (fun j => ho j) i
          change IsUnit (φ (_*_)) ∧ φ (_*_-_*_)=(old j-old k)*φ (_*_)
          simp only [map_mul,map_sub]
          change IsUnit (D j*D k) ∧ N j*D k-N k*D j=(old j-old k)*(D j*D k)
          exact ⟨(hd j).mul (hd k),by rw [hn j,hn k];ring⟩
        | mul j k =>
          have hy : old j*old k=y := by simpa [value] using hg
          subst y
          refine Fin.cases ?_ (fun j => ho j) i
          change IsUnit (φ (_*_)) ∧ φ (_*_)=(old j*old k)*φ (_*_)
          simp only [map_mul]
          change IsUnit (D j*D k) ∧ N j*N k=(old j*old k)*(D j*D k)
          exact ⟨(hd j).mul (hd k),by rw [hn j,hn k];ring⟩
        | div j k =>
          have hunit : IsUnit (old k) := by
            by_contra hn
            simp [value,hn] at hg
          have hy : old j*Ring.inverse (old k)=y := by simpa [value,hunit] using hg
          subst y
          refine Fin.cases ?_ (fun j => ho j) i
          change IsUnit (φ (_*_)) ∧ φ (_*_)=(old j*Ring.inverse (old k))*φ (_*_)
          simp only [map_mul]
          change IsUnit (D j*N k) ∧ N j*D k=(old j*Ring.inverse (old k))*(D j*N k)
          rw [hn j,hn k]
          refine ⟨(hd j).mul (hunit.mul (hd k)),?_⟩
          have hcan := Ring.inverse_mul_cancel (old k) hunit
          linear_combination -(old j*D j*D k)*hcan

noncomputable def run (φ : A→+*S) (t : Trace I A) (x : I→A) : Option S :=
  (evaluate φ x t.program).map (fun v => v t.output)

noncomputable def num (t : Trace I A) := (compile t.program).body.formal.values MvPolynomial.X
  ((compile t.program).numerator t.output)

noncomputable def den (t : Trace I A) := (compile t.program).body.formal.values MvPolynomial.X
  ((compile t.program).denominator t.output)

theorem run_polynomials (φ : A→+*S) (t : Trace I A) (x : I→A) (y : S) (h : run φ t x=some y) :
    IsUnit (φ (MvPolynomial.eval x (den t))) ∧
      φ (MvPolynomial.eval x (num t)) = y*φ (MvPolynomial.eval x (den t)) := by
  cases hv : evaluate φ x t.program with
  | none => simp [run,hv] at h
  | some v =>
    have hy : v t.output=y := by simpa [run,hv] using h
    simpa only [num,den,formal_output,hy] using cleared_values φ x t.program v hv t.output

#print axioms compile_cost
#print axioms cleared_values
#print axioms run_polynomials

end Paper7.UnitCircuit
