import Paper7.FiniteArithmetic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

/-! Charged local tabulation. All marking monomials share the actual prefix
computation. The table coefficients are separately computed ordinary pinned
extension counts, never symbolic word inputs. -/

namespace Paper7.GadgetTabulation

open scoped BigOperators
open TreeDescent FiniteArithmetic

variable {R : Type} [CommSemiring R]

abbrev Assignment (n : ℕ) := Fin n → Bool
abbrev Input (n : ℕ) := Fin n × Bool

noncomputable def marks : (n : ℕ) → Circuit R (Input n) (Assignment n)
  | 0 => .wiring fun _ => .inr 1
  | n+1 => .seq (.par
      (.wiring fun b => .inl (0,b))
      (.seq (.wiring fun ib => .inl (ib.1.succ,ib.2)) (marks n)))
    (collect fun a => .binary .mul (.atom (.inl (.inl (a 0))))
      (.atom (.inl (.inr (fun i => a i.succ)))))

theorem marks_gates (n : ℕ) : (marks (R:=R) n).gates+2=2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [marks,Circuit.gates,zero_add,collect_ops,Expr.ops]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,
        Fintype.card_bool,Fintype.card_fin,smul_eq_mul,mul_one]
      omega

theorem marks_correct (n : ℕ) (x : Input n → R) (a : Assignment n) :
    evaluate (marks (R:=R) n) x a=∏ i, x (i,a i) := by
  induction n with
  | zero => simp [marks,evaluate]
  | succ n ih =>
      simp only [marks,evaluate,collect_value,exprValue,operation,Sum.elim_inl,
        Sum.elim_inr]
      rw [ih,Fin.prod_univ_succ]

noncomputable def table (a b : ℕ) (n : Assignment a → Assignment b → R) :
    Circuit R (Input b) (Assignment a) :=
  .seq (marks b) (collect fun y => finiteSum fun z : Assignment b =>
    .binary .mul (.atom (.inr (n y z))) (.atom (.inl z)))

theorem table_correct (a b : ℕ) (n : Assignment a → Assignment b → R)
    (x : Input b → R) (y : Assignment a) :
    evaluate (table a b n) x y=∑ z, n y z*∏ i, x (i,z i) := by
  simp only [table,evaluate,collect_value,finiteSum_value,exprValue,operation,
    Sum.elim_inr,Sum.elim_inl,marks_correct,id_eq]

theorem table_gates (a b : ℕ) (n : Assignment a → Assignment b → R) :
    (table a b n).gates+2=2^(b+1)+2^(a+b+1) := by
  simp only [table,Circuit.gates,collect_ops,finiteSum_ops,Expr.ops]
  simp only [Nat.reduceAdd,Finset.sum_const,Finset.card_univ,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin,smul_eq_mul,mul_one]
  have hm := marks_gates (R:=R) b
  simp only [pow_add,pow_succ] at hm ⊢
  nlinarith

def ordinaryCount {a b c : ℕ}
    (accept : Assignment a → Assignment b → Assignment c → Bool)
    (y : Assignment a) (z : Assignment b) : ℕ :=
  ∑ w, if accept y z w then 1 else 0

/-- This is the actual list of all ordinary calls made by exhaustive
tabulation; no table-value oracle occurs in the definition. -/
noncomputable def ordinaryCalls (a b c : ℕ) :
    List (Assignment a × Assignment b × Assignment c) :=
  (Finset.univ : Finset (Assignment a × Assignment b × Assignment c)).toList

theorem call_count (a b c : ℕ) : (ordinaryCalls a b c).length=2^(a+b+c) := by
  simp [ordinaryCalls,Fintype.card_prod,pow_add,mul_assoc]

theorem calls_once (a b c : ℕ) : (ordinaryCalls a b c).Nodup ∧
    ∀ t : Assignment a × Assignment b × Assignment c, t∈ordinaryCalls a b c := by
  exact ⟨Finset.nodup_toList _,fun t => by simp [ordinaryCalls]⟩

theorem ordinary_table {a b c : ℕ}
    (accept : Assignment a → Assignment b → Assignment c → Bool)
    (x : Input b → R) (y : Assignment a) :
    evaluate (table a b (fun y z => (ordinaryCount accept y z:R))) x y=
      ∑ z, ∑ w, if accept y z w then ∏ i, x (i,z i) else 0 := by
  rw [table_correct]
  simp only [ordinaryCount,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    Finset.sum_mul,ite_mul,one_mul,zero_mul]

#print axioms marks_gates
#print axioms marks_correct
#print axioms table_correct
#print axioms table_gates
#print axioms call_count
#print axioms calls_once
#print axioms ordinary_table

end Paper7.GadgetTabulation
