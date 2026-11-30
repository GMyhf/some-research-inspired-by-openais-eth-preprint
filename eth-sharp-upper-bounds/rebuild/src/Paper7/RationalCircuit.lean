import Paper7.SharedCircuit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Clearing denominators of an actually executable shared rational program.
The target is an explicit arithmetic DAG with at most four instructions per
source instruction and one initial constant. No expression-tree expansion is
used and division legality is retained at every realized input. -/

namespace Paper7.RationalCircuit

open SharedCircuit

inductive Gate (I F : Type*) (n : ℕ) where
  | input (i : I)
  | constant (c : F)
  | add (i j : Fin n)
  | sub (i j : Fin n)
  | mul (i j : Fin n)
  | div (i j : Fin n)

variable {I F : Type*} [Field F]

attribute [local instance] Classical.propDecidable

noncomputable def Gate.value (x : I → F) {n : ℕ} (g : Gate I F n) (old : Fin n → F) : Option F :=
  match g with
  | .input i => some (x i)
  | .constant c => some c
  | .add i j => some (old i+old j)
  | .sub i j => some (old i-old j)
  | .mul i j => some (old i*old j)
  | .div i j => if old j = 0 then none else some (old i/old j)

noncomputable def evaluate (x : I → F) :
    {n : ℕ} → Program (Gate I F) n → Option (Fin n → F)
  | _, .empty => some Fin.elim0
  | _, .push p g => do
      let old ← evaluate x p
      let value ← g.value x old
      pure (Fin.cases value old)

structure Cleared (I F : Type*) (n : ℕ) where
  length : ℕ
  body : Program (ArithGate I F) length
  one : Fin length
  numerator : Fin n → Fin length
  denominator : Fin n → Fin length

def leaf {n : ℕ} (c : Cleared I F n) (g : ArithGate I F c.length) : Cleared I F (n+1) where
  length := c.length+1
  body := .push c.body g
  one := c.one.succ
  numerator := Fin.cases 0 (fun i => (c.numerator i).succ)
  denominator := Fin.cases c.one.succ (fun i => (c.denominator i).succ)

def product {n : ℕ} (c : Cleared I F n) (i j : Fin n) : Cleared I F (n+1) where
  length := c.length+2
  body := .push (.push c.body (.mul (c.numerator i) (c.numerator j)))
    (.mul (c.denominator i).succ (c.denominator j).succ)
  one := c.one.succ.succ
  numerator := Fin.cases 1 (fun i => (c.numerator i).succ.succ)
  denominator := Fin.cases 0 (fun i => (c.denominator i).succ.succ)

def quotient {n : ℕ} (c : Cleared I F n) (i j : Fin n) : Cleared I F (n+1) where
  length := c.length+2
  body := .push (.push c.body (.mul (c.numerator i) (c.denominator j)))
    (.mul (c.denominator i).succ (c.numerator j).succ)
  one := c.one.succ.succ
  numerator := Fin.cases 1 (fun i => (c.numerator i).succ.succ)
  denominator := Fin.cases 0 (fun i => (c.denominator i).succ.succ)

def addition {n : ℕ} (c : Cleared I F n) (i j : Fin n) (subtract : Bool) : Cleared I F (n+1) where
  length := c.length+4
  body := .push
    (.push
      (.push (.push c.body (.mul (c.numerator i) (c.denominator j)))
        (.mul (c.numerator j).succ (c.denominator i).succ))
      (if subtract then .sub 1 0 else .add 1 0))
    (.mul (c.denominator i).succ.succ.succ (c.denominator j).succ.succ.succ)
  one := c.one.succ.succ.succ.succ
  numerator := Fin.cases 1 (fun i => (c.numerator i).succ.succ.succ.succ)
  denominator := Fin.cases 0 (fun i => (c.denominator i).succ.succ.succ.succ)

def compile : {n : ℕ} → Program (Gate I F) n → Cleared I F n
  | _, .empty => ⟨1,.push .empty (.constant 1),0,Fin.elim0,Fin.elim0⟩
  | _, .push p (.input i) => leaf (compile p) (.input i)
  | _, .push p (.constant c) => leaf (compile p) (.constant c)
  | _, .push p (.add i j) => addition (compile p) i j false
  | _, .push p (.sub i j) => addition (compile p) i j true
  | _, .push p (.mul i j) => product (compile p) i j
  | _, .push p (.div i j) => quotient (compile p) i j

theorem cleared_cost {n : ℕ} (p : Program (Gate I F) n) : (compile p).length ≤ 4*n+1 := by
  induction p with
  | empty => simp [compile]
  | push p g ih =>
    cases g <;> simp only [compile,leaf,addition,product,quotient] <;> omega

theorem one_value {n : ℕ} (p : Program (Gate I F) n) (x : I → F) :
    (compile p).body.values x (compile p).one = 1 := by
  induction p with
  | empty => rfl
  | push p g ih => cases g <;> exact ih

private theorem add_fraction (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a*d+c*b)/(b*d) = a/b+c/d := by field_simp

private theorem sub_fraction (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a*d-c*b)/(b*d) = a/b-c/d := by field_simp

private theorem quotient_fraction (a b c d : F) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a*d)/(b*c) = (a/b)/(c/d) := by field_simp

/-- Denominators remain nonzero on every input where the original program
actually executes, even if it uses zero tests implicitly through division. -/
theorem cleared_values {n : ℕ} (p : Program (Gate I F) n) (x : I → F)
    (v : Fin n → F) (hv : evaluate x p = some v) (i : Fin n) :
    (compile p).body.values x ((compile p).denominator i) ≠ 0 ∧
      (compile p).body.values x ((compile p).numerator i) /
        (compile p).body.values x ((compile p).denominator i) = v i := by
  induction p with
  | empty => exact Fin.elim0 i
  | @push n p g ih =>
    cases hp : evaluate x p with
    | none => simp [evaluate,hp] at hv
    | some old =>
      cases hg : g.value x old with
      | none => simp [evaluate,hp,hg] at hv
      | some y =>
        have he : Fin.cases y old = v := by simpa [evaluate,hp,hg] using hv
        subst v
        have ho (j : Fin n) := ih old hp j
        cases g with
        | input j =>
          have hy : x j = y := by simpa [Gate.value] using hg
          subst y
          refine Fin.cases ?_ (fun j => ho j) i
          change (compile p).body.values x (compile p).one ≠ 0 ∧
            x j/(compile p).body.values x (compile p).one = x j
          simp [one_value]
        | constant c =>
          have hy : c = y := by simpa [Gate.value] using hg
          subst y
          refine Fin.cases ?_ (fun j => ho j) i
          change (compile p).body.values x (compile p).one ≠ 0 ∧
            c/(compile p).body.values x (compile p).one = c
          simp [one_value]
        | add j k =>
          have hy : old j+old k = y := by simpa [Gate.value] using hg
          subst y
          refine Fin.cases ?_ (fun j => ho j) i
          change _*_ ≠ 0 ∧ (_*_+_*_)/(_*_) = old j+old k
          exact ⟨mul_ne_zero (ho j).1 (ho k).1,
            (add_fraction _ _ _ _ (ho j).1 (ho k).1).trans (congrArg₂ (·+·) (ho j).2 (ho k).2)⟩
        | sub j k =>
          have hy : old j-old k = y := by simpa [Gate.value] using hg
          subst y
          refine Fin.cases ?_ (fun j => ho j) i
          change _*_ ≠ 0 ∧ (_*_-_*_)/(_*_) = old j-old k
          exact ⟨mul_ne_zero (ho j).1 (ho k).1,
            (sub_fraction _ _ _ _ (ho j).1 (ho k).1).trans (congrArg₂ (·-·) (ho j).2 (ho k).2)⟩
        | mul j k =>
          have hy : old j*old k = y := by simpa [Gate.value] using hg
          subst y
          refine Fin.cases ?_ (fun j => ho j) i
          change _*_ ≠ 0 ∧ (_*_)/(_*_) = old j*old k
          refine ⟨mul_ne_zero (ho j).1 (ho k).1,?_⟩
          rw [mul_div_mul_comm]
          exact congrArg₂ (·*·) (ho j).2 (ho k).2
        | div j k =>
          have hk : old k ≠ 0 := by intro h; simp [Gate.value,h] at hg
          have hy : old j/old k = y := by simpa [Gate.value,hk] using hg
          have hn : (compile p).body.values x ((compile p).numerator k) ≠ 0 := by
            intro h
            apply hk
            rw [← (ho k).2,h,zero_div]
          subst y
          refine Fin.cases ?_ (fun j => ho j) i
          change _*_ ≠ 0 ∧ (_*_)/(_*_) = old j/old k
          exact ⟨mul_ne_zero (ho j).1 hn,
            (quotient_fraction _ _ _ _ (ho j).1 hn (ho k).1).trans
              (congrArg₂ (·/·) (ho j).2 (ho k).2)⟩

noncomputable def numeratorPolynomial {n : ℕ} (p : Program (Gate I F) n) (i : Fin n) :
    MvPolynomial I F := (compile p).body.formal.values MvPolynomial.X ((compile p).numerator i)

noncomputable def denominatorPolynomial {n : ℕ} (p : Program (Gate I F) n) (i : Fin n) :
    MvPolynomial I F := (compile p).body.formal.values MvPolynomial.X ((compile p).denominator i)

theorem polynomial_values {n : ℕ} (p : Program (Gate I F) n) (x : I → F)
    (v : Fin n → F) (hv : evaluate x p = some v) (i : Fin n) :
    MvPolynomial.eval x (denominatorPolynomial p i) ≠ 0 ∧
      MvPolynomial.eval x (numeratorPolynomial p i) /
        MvPolynomial.eval x (denominatorPolynomial p i) = v i := by
  simpa only [numeratorPolynomial,denominatorPolynomial,formal_output] using cleared_values p x v hv i

structure Trace (I F : Type*) where
  length : ℕ
  program : Program (Gate I F) length
  output : Fin length

noncomputable def Trace.run (t : Trace I F) (x : I → F) : Option F :=
  (evaluate x t.program).map (fun v => v t.output)

noncomputable def Trace.num (t : Trace I F) := numeratorPolynomial t.program t.output
noncomputable def Trace.den (t : Trace I F) := denominatorPolynomial t.program t.output

theorem Trace.run_polynomials (t : Trace I F) (x : I → F) (y : F) (hy : t.run x = some y) :
    MvPolynomial.eval x t.den ≠ 0 ∧ MvPolynomial.eval x t.num / MvPolynomial.eval x t.den = y := by
  cases hv : evaluate x t.program with
  | none => simp [Trace.run,hv] at hy
  | some v =>
    have he : v t.output = y := by simpa [Trace.run,hv] using hy
    rw [← he]
    exact polynomial_values t.program x v hv t.output

theorem Trace.den_ne_zero (t : Trace I F) (x : I → F) (y : F) (hy : t.run x = some y) :
    t.den ≠ 0 := by
  intro h
  have he := (t.run_polynomials x y hy).1
  simp [h] at he

#print axioms cleared_cost
#print axioms one_value
#print axioms cleared_values
#print axioms polynomial_values
#print axioms Trace.run_polynomials
#print axioms Trace.den_ne_zero

end Paper7.RationalCircuit
