import Paper7.DynamicThreshold
import Paper7.TruthPartialPins
import Paper7.LinearHamiltonian
import Mathlib.Logic.Equiv.Prod

/-! The full finite-alphabet extension uses data bits as actual inputs,
dynamic comparisons, and pinned data only. Zero-weight coordinates have
one forced-zero witness rather than an unintended 2^B multiplicity. -/

namespace Paper7.FullBoxVerifier

open TruthComposition TruthInlining BooleanExpressions FiniteThreshold
open scoped BigOperators Classical

variable {E : Type} {m B : ℕ}

abbrev Data (E : Type) (B : ℕ) := E×Fin B
abbrev Input (E : Type) (B : ℕ) := Data E B ⊕ Data E B

def weight (a : Data E B → Bool) (e : E) : ℕ := number (fun i => a (e,i))
def support (a : Data E B → Bool) (e : E) : Bool := decide (weight a e≠0)

def supportExpr (e : E) : Expr (Input E B) :=
  .not (DynamicThreshold.zero (fun i => .inl (e,i)))

theorem supportExpr_correct (e : E) (a y : Data E B → Bool) :
    (supportExpr e).eval (Sum.elim a y)=support a e := by
  apply Bool.eq_iff_iff.mpr
  simp only [supportExpr,Expr.eval,Bool.not_eq_true',Bool.eq_false_iff,
    support,decide_eq_true_eq]
  exact not_congr (DynamicThreshold.zero_correct (fun i => Sum.inl (e,i)) (Sum.elim a y))

def supportCircuit (enum : Fin m ≃ E) (c : Circuit E) : Circuit (Input E B) :=
  let p := bundle m (fun i => ofExpr (supportExpr (enum i)))
  let t := expand p.body (fun e => Sum.inr (p.outputs (enum.symm e))) c.body
  ⟨t.length,t.body,t.fresh c.output⟩

theorem supportCircuit_correct (enum : Fin m ≃ E) (c : Circuit E) (a y : Data E B → Bool) :
    (supportCircuit enum c).eval (Sum.elim a y)=c.eval (support a) := by
  let p := bundle m (fun i => ofExpr (supportExpr (B:=B) (enum i)))
  have h := (expand_correct p.body (fun e => Sum.inr (p.outputs (enum.symm e))) c.body (Sum.elim a y)).2 c.output
  have he : (fun e => Sum.elim (Sum.elim a y) (p.body.run (TruthCNF.Gate.value (Sum.elim a y)))
      (Sum.inr (p.outputs (enum.symm e))))=support a := by
    funext e
    change p.body.run (TruthCNF.Gate.value (Sum.elim a y)) (p.outputs (enum.symm e))=support a e
    rw [bundle_correct,ofExpr_eval,supportExpr_correct,enum.apply_symm_apply]
  change (expand p.body (fun e => Sum.inr (p.outputs (enum.symm e))) c.body).body.run
    (TruthCNF.Gate.value (Sum.elim a y))
      ((expand p.body (fun e => Sum.inr (p.outputs (enum.symm e))) c.body).fresh c.output)=_
  rw [h,he]
  rfl

theorem supportCircuit_length (enum : Fin m ≃ E) (c : Circuit E) :
    (supportCircuit (B:=B) enum c).length=m*(4*B+2)+c.length := by
  simp [supportCircuit,expand_length,bundle_length,ofExpr_length,supportExpr,Expr.charge,
    DynamicThreshold.zero_charge]

def guardExpr (enum : Fin m ≃ E) : Expr (Input E B) :=
  BooleanExpressions.all (List.ofFn (fun i => DynamicThreshold.guard
    (fun b => .inl (enum i,b)) (fun b => .inr (enum i,b))))

theorem guardExpr_correct (enum : Fin m ≃ E) (a y : Data E B → Bool) :
    (guardExpr enum).eval (Sum.elim a y)=true ↔ ∀ e, weight y e<max 1 (weight a e) := by
  simp only [guardExpr,BooleanExpressions.all_eval,List.mem_ofFn,forall_exists_index,
    forall_apply_eq_imp_iff,DynamicThreshold.guard_correct]
  change (∀ i, weight y (enum i)<max 1 (weight a (enum i))) ↔ _
  exact enum.forall_congr (fun _ => Iff.rfl)

def compile (enum : Fin m ≃ E) (c : Circuit E) : Circuit (Input E B) :=
  combine (· && ·) (supportCircuit enum c) (ofExpr (guardExpr enum))

theorem compile_correct (enum : Fin m ≃ E) (c : Circuit E) (a y : Data E B → Bool) :
    (compile enum c).eval (Sum.elim a y)=true ↔
      c.eval (support a)=true ∧ ∀ e, weight y e<max 1 (weight a e) := by
  simp only [compile,combine_eval,Bool.and_eq_true,supportCircuit_correct,ofExpr_eval,guardExpr_correct]

theorem compile_length (enum : Fin m ≃ E) (c : Circuit E) :
    (compile (B:=B) enum c).length=c.length+m*(39*B+16)+2 := by
  simp [compile,combine_length,supportCircuit_length,ofExpr_length,guardExpr,
    BooleanExpressions.all_charge,List.sum_ofFn,DynamicThreshold.guard_charge]
  ring

variable [Fintype E]

noncomputable def curryWitness (a : Data E B → Bool) :
    {y : Data E B → Bool // ∀ e, weight y e<max 1 (weight a e)} ≃
      {y : E → Fin B → Bool // ∀ e, number (y e)<max 1 (weight a e)} :=
  (Equiv.curry E (Fin B) Bool).subtypeEquiv (fun _ => Iff.rfl)

theorem constrained_count (a : Data E B → Bool) :
    Nat.card {y : Data E B → Bool // ∀ e, weight y e<max 1 (weight a e)}=
      ∏ e, max 1 (weight a e) := by
  rw [Nat.card_congr (curryWitness a)]
  exact DynamicThreshold.joint_count B (fun e i => a (e,i))

theorem accepted_count (enum : Fin m ≃ E) (c : Circuit E) (a : Data E B → Bool) :
    Nat.card {y : Data E B → Bool // (compile enum c).eval (Sum.elim a y)=true}=
      if c.eval (support a) then ∏ e, max 1 (weight a e) else 0 := by
  let eqv := Equiv.subtypeEquivRight (compile_correct enum c a)
  rw [Nat.card_congr eqv]
  by_cases h : c.eval (support a)=true
  · let e := Equiv.subtypeEquivRight (fun y : Data E B → Bool =>
      (and_iff_right h : (c.eval (support a)=true ∧ ∀ e, weight y e<max 1 (weight a e)) ↔
        ∀ e, weight y e<max 1 (weight a e)))
    rw [Nat.card_congr e,constrained_count,if_pos h]
  · rw [if_neg h]
    letI : IsEmpty {y : Data E B → Bool //
        c.eval (support a)=true ∧ ∀ e, weight y e<max 1 (weight a e)} :=
      ⟨fun y => h y.property.1⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

theorem pinned_count (enum : Fin m ≃ E) (c : Circuit E) (a : Data E B → Bool) :
    Nat.card {y : Input E B ⊕ Fin (compile enum c).length → Bool //
      DefinitionalCNF.Holds (TruthPartialPins.formula (compile enum c) a) y}=
      if c.eval (support a) then ∏ e, max 1 (weight a e) else 0 := by
  rw [TruthPartialPins.exact_count,accepted_count]

#print axioms supportCircuit_correct
#print axioms compile_correct
#print axioms compile_length
#print axioms constrained_count
#print axioms accepted_count
#print axioms pinned_count

end Paper7.FullBoxVerifier
