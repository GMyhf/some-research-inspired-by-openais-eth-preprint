import Paper7.FiniteArithmetic
import Paper7.FiniteThreshold
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.Basic

/-! Actual linear-size weighted comparison. The two word operands are
interleaved by bit position. All identities hold over every commutative
semiring, hence also for independent formal literal marks. -/

namespace Paper7.ComparisonWeighted

open scoped BigOperators
open TreeDescent FiniteArithmetic

variable {R : Type} [CommSemiring R]

abbrev Input (n : ℕ) := (Fin n × Bool) × Bool

def weight {n : ℕ} (u : Fin n → Bool → R) (a : Fin n → Bool) : R :=
  ∏ i, u i (a i)

def total {n : ℕ} (u v : Fin n → Bool → R) : R :=
  ∑ a, ∑ b, weight u a * weight v b

def equal {n : ℕ} (u v : Fin n → Bool → R) : R :=
  ∑ a, ∑ b, if FiniteThreshold.number b=FiniteThreshold.number a then
    weight u a * weight v b else 0

def greater {n : ℕ} (u v : Fin n → Bool → R) : R :=
  ∑ a, ∑ b, if FiniteThreshold.number b<FiniteThreshold.number a then
    weight u a * weight v b else 0

theorem sum_words (n : ℕ) (f : (Fin (n+1) → Bool) → R) :
    (∑ a, f a)=∑ h : Bool, ∑ t : Fin n → Bool, f (Fin.cons h t) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) f,
    Fintype.sum_prod_type]
  rfl

theorem weight_cons {n : ℕ} (u : Fin (n+1) → Bool → R)
    (h : Bool) (a : Fin n → Bool) :
    weight u (Fin.cons h a)=u 0 h*weight (fun i => u i.succ) a := by
  simp [weight,Fin.prod_univ_succ]

theorem number_cons (n : ℕ) (h : Bool) (a : Fin n → Bool) :
    FiniteThreshold.number (Fin.cons h a)=
      (if h then 2^n else 0)+FiniteThreshold.number a := by
  simp [FiniteThreshold.number]

theorem eq_cons {n : ℕ} (h k : Bool) (a b : Fin n → Bool) :
    FiniteThreshold.number (Fin.cons k b)=FiniteThreshold.number (Fin.cons h a) ↔
      k=h ∧ FiniteThreshold.number b=FiniteThreshold.number a := by
  have ha := FiniteThreshold.number_lt a
  have hb := FiniteThreshold.number_lt b
  cases h <;> cases k <;> simp [number_cons] <;> omega

theorem lt_cons {n : ℕ} (h k : Bool) (a b : Fin n → Bool) :
    FiniteThreshold.number (Fin.cons k b)<FiniteThreshold.number (Fin.cons h a) ↔
      (h=true ∧ k=false) ∨ (k=h ∧ FiniteThreshold.number b<FiniteThreshold.number a) := by
  have ha := FiniteThreshold.number_lt a
  have hb := FiniteThreshold.number_lt b
  cases h <;> cases k <;> simp [number_cons] <;> omega

theorem total_succ {n : ℕ} (u v : Fin (n+1) → Bool → R) :
    total u v=(u 0 false+u 0 true)*(v 0 false+v 0 true)*
      total (fun i => u i.succ) (fun i => v i.succ) := by
  unfold total
  rw [sum_words]
  simp_rw [sum_words n,weight_cons]
  simp only [Fintype.sum_bool]
  simp_rw [← Finset.sum_add_distrib]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem equal_succ {n : ℕ} (u v : Fin (n+1) → Bool → R) :
    equal u v=(u 0 false*v 0 false+u 0 true*v 0 true)*
      equal (fun i => u i.succ) (fun i => v i.succ) := by
  unfold equal
  rw [sum_words]
  simp_rw [sum_words n,weight_cons,eq_cons]
  simp only [Fintype.sum_bool]
  simp
  simp_rw [← Finset.sum_add_distrib]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> ring

theorem greater_succ {n : ℕ} (u v : Fin (n+1) → Bool → R) :
    greater u v=u 0 true*v 0 false*total (fun i => u i.succ) (fun i => v i.succ)+
      (u 0 false*v 0 false+u 0 true*v 0 true)*
        greater (fun i => u i.succ) (fun i => v i.succ) := by
  unfold greater total
  rw [sum_words]
  simp_rw [sum_words n,weight_cons,lt_cons]
  simp only [Fintype.sum_bool]
  simp
  simp_rw [← Finset.sum_add_distrib]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> ring

def states {n : ℕ} (u v : Fin n → Bool → R) : Fin 3 → R :=
  ![total u v, equal u v, greater u v]

private def atom (w b : Bool) : Expr R (Bool × Bool) := .atom (.inl (w,b))

def headExpr : Fin 3 → Expr R (Bool × Bool) :=
  ![.binary .mul (.binary .add (atom false false) (atom false true))
      (.binary .add (atom true false) (atom true true)),
    .binary .add (.binary .mul (atom false false) (atom true false))
      (.binary .mul (atom false true) (atom true true)),
    .binary .mul (atom false true) (atom true false)]

def stepExpr : Fin 3 → Expr R (Fin 3 ⊕ Fin 3) :=
  ![.binary .mul (.atom (.inl (.inl 0))) (.atom (.inl (.inr 0))),
    .binary .mul (.atom (.inl (.inl 1))) (.atom (.inl (.inr 1))),
    .binary .add
      (.binary .mul (.atom (.inl (.inl 2))) (.atom (.inl (.inr 0))))
      (.binary .mul (.atom (.inl (.inl 1))) (.atom (.inl (.inr 2))))]

/-- The three head coefficients are computed once and reused. -/
def step : Circuit R ((Bool × Bool) ⊕ Fin 3) (Fin 3) :=
  .seq (.par
    (.seq (.wiring fun i => .inl (.inl i)) (.bundle fun i => (headExpr i).compile))
    (.wiring fun i => .inl (.inr i)))
    (.bundle fun i => (stepExpr i).compile)

omit [CommSemiring R] in
theorem step_gates : (step (R:=R)).gates=12 := by
  simp [step,Circuit.gates,headExpr,stepExpr,Expr.ops,atom,Fin.sum_univ_succ]

def compile : (n : ℕ) → Circuit R (Input n) (Fin 3)
  | 0 => .wiring fun i => .inr (![1,1,0] i)
  | n+1 => .seq (.par
      (.wiring fun i => .inl ((0,i.1),i.2))
      (.seq (.wiring fun i => .inl ((i.1.1.succ,i.1.2),i.2)) (compile n))) step

theorem compile_gates (n : ℕ) : (compile (R:=R) n).gates=12*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [compile,Circuit.gates,ih,step_gates,Nat.mul_succ]

theorem step_correct {n : ℕ} (u v : Fin (n+1) → Bool → R) :
    evaluate (step (R:=R))
      (Sum.elim (fun w => if w.1 then v 0 w.2 else u 0 w.2)
        (states (fun i => u i.succ) (fun i => v i.succ))) = states u v := by
  funext i
  fin_cases i <;>
    simp [step,evaluate,compiled_expr,headExpr,stepExpr,exprValue,operation,atom,states,
      total_succ,equal_succ,greater_succ]

theorem compile_correct {n : ℕ} (x : Input n → R) :
    evaluate (compile (R:=R) n) x =
      states (fun i b => x ((i,false),b)) (fun i b => x ((i,true),b)) := by
  induction n with
  | zero =>
      funext i
      fin_cases i <;> simp [compile,evaluate,states,total,equal,greater,weight,
        FiniteThreshold.number]
  | succ n ih =>
      simp only [compile,evaluate]
      rw [ih]
      convert step_correct (fun i b => x ((i,false),b)) (fun i b => x ((i,true),b)) using 1
      congr 1
      funext j
      cases j with
      | inl w => rcases w with ⟨w,b⟩; cases w <;> rfl
      | inr i => rfl

def comparisonCircuit (n : ℕ) : Circuit R (Input n) Unit :=
  .seq (compile n) (.gate .add (.inl 1) (.inl 2))

theorem comparison_gates (n : ℕ) : (comparisonCircuit (R:=R) n).gates=12*n+1 := by
  simp [comparisonCircuit,Circuit.gates,compile_gates]

theorem comparison_correct (n : ℕ) (x : Input n → R) :
    evaluate (comparisonCircuit (R:=R) n) x ()=
      ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        if FiniteThreshold.number b≤FiniteThreshold.number a then
          weight (fun i c => x ((i,false),c)) a *
            weight (fun i c => x ((i,true),c)) b else 0 := by
  simp only [comparisonCircuit,evaluate,operation,Sum.elim_inl]
  rw [compile_correct]
  change equal (fun i b => x ((i,false),b)) (fun i b => x ((i,true),b)) +
    greater (fun i b => x ((i,false),b)) (fun i b => x ((i,true),b)) = _
  simp only [equal,greater,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> simp_all <;> omega

/-- Formal literal indeterminates, not a finite-field evaluation test. -/
theorem comparison_polynomial (n : ℕ) :
    evaluate (comparisonCircuit (R:=MvPolynomial (Input n) R) n) MvPolynomial.X ()=
      ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        if FiniteThreshold.number b≤FiniteThreshold.number a then
          (∏ i, MvPolynomial.X ((i,false),a i)) *
            ∏ i, MvPolynomial.X ((i,true),b i) else 0 :=
  comparison_correct n MvPolynomial.X

#print axioms total_succ
#print axioms equal_succ
#print axioms greater_succ
#print axioms compile_correct
#print axioms comparison_gates
#print axioms comparison_correct
#print axioms comparison_polynomial

end Paper7.ComparisonWeighted
