import Paper7.FiniteThreshold
import Paper7.DefinitionalCNF
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma

/-! An actual parsimonious width-three encoding of general nonnegative
literal weights. Witnesses have exactly their declared binary widths. -/

namespace Paper7.WeightedCNF

open SharedCircuit BooleanExpressions FiniteThreshold
open scoped BigOperators

variable {r : ℕ}

abbrev Input (width : Fin r → ℕ) := Fin r ⊕ (i : Fin r) × Fin (width i)

def guard (width : Fin r → ℕ) (weight : (i : Fin r) → Bool → (Fin (width i) → Bool))
    (i : Fin r) : Expr (Input width) :=
  .or (.and (.input (.inl i))
      (lessConstant (fun j => .inr ⟨i,j⟩) (weight i true)))
    (.and (.not (.input (.inl i)))
      (lessConstant (fun j => .inr ⟨i,j⟩) (weight i false)))

theorem guard_correct (width : Fin r → ℕ)
    (weight : (i : Fin r) → Bool → (Fin (width i) → Bool))
    (i : Fin r) (x : Input width → Bool) :
    (guard width weight i).eval x = true ↔
      number (fun j => x (.inr ⟨i,j⟩)) < number (weight i (x (.inl i))) := by
  cases hx : x (.inl i) <;>
    simp [guard,Expr.eval,hx,lessConstant_correct,Function.comp_def]

theorem guard_charge (width : Fin r → ℕ)
    (weight : (i : Fin r) → Bool → (Fin (width i) → Bool)) (i : Fin r) :
    (guard width weight i).charge = 46*width i+12 := by
  simp [guard,Expr.charge,lessConstant_charge]
  omega

def formula (width : Fin r → ℕ)
    (weight : (i : Fin r) → Bool → (Fin (width i) → Bool)) (source : Expr (Fin r)) :
    Expr (Input width) :=
  .and (source.map Sum.inl) (all (List.ofFn (guard width weight)))

theorem formula_correct (width : Fin r → ℕ)
    (weight : (i : Fin r) → Bool → (Fin (width i) → Bool))
    (source : Expr (Fin r)) (x : Input width → Bool) :
    (formula width weight source).eval x = true ↔
      source.eval (fun i => x (.inl i)) = true ∧
        ∀ i, number (fun j => x (.inr ⟨i,j⟩)) < number (weight i (x (.inl i))) := by
  simp [formula,Expr.eval,Expr.eval_map,all_eval,guard_correct,Function.comp_def]

theorem formula_charge (width : Fin r → ℕ)
    (weight : (i : Fin r) → Bool → (Fin (width i) → Bool)) (source : Expr (Fin r)) :
    (formula width weight source).charge = source.charge+46*(∑ i, width i)+14*r+3 := by
  simp [formula,Expr.charge,Expr.charge_map,all_charge,List.map_ofFn,guard_charge,
    List.sum_ofFn,Finset.sum_add_distrib,Finset.mul_sum]
  omega

abbrev Accepted (source : Expr (Fin r)) := {x : Fin r → Bool // source.eval x = true}

abbrev Witnesses (width : Fin r → ℕ)
    (weight : (i : Fin r) → Bool → (Fin (width i) → Bool)) (source : Expr (Fin r)) :=
  (x : Accepted source) × ((i : Fin r) →
    {w : Fin (width i) → Bool // number w < number (weight i (x.val i))})

/-- Separating original input bits from witness bits gives the exact
assignment-by-assignment multiplicity, including zero weights. -/
def witnessEquiv (width : Fin r → ℕ)
    (weight : (i : Fin r) → Bool → (Fin (width i) → Bool)) (source : Expr (Fin r)) :
    {x : Input width → Bool // (formula width weight source).eval x = true} ≃
      Witnesses width weight source where
  toFun x :=
    ⟨⟨fun i => x.val (.inl i),(formula_correct width weight source x.val).mp x.property |>.1⟩,
      fun i => ⟨fun j => x.val (.inr ⟨i,j⟩),
        (formula_correct width weight source x.val).mp x.property |>.2 i⟩⟩
  invFun x :=
    ⟨Sum.elim x.1.val (fun a => (x.2 a.1).val a.2),
      (formula_correct width weight source _).mpr ⟨x.1.property,fun i => (x.2 i).property⟩⟩
  left_inv x := by
    apply Subtype.ext
    funext a
    cases a with
    | inl i => rfl
    | inr a => rfl
  right_inv x := by
    cases x
    rfl

theorem witness_count (width : Fin r → ℕ)
    (weight : (i : Fin r) → Bool → (Fin (width i) → Bool)) (source : Expr (Fin r)) :
    Nat.card {x : Input width → Bool // (formula width weight source).eval x = true} =
      ∑ x : Accepted source, ∏ i, number (weight i (x.val i)) := by
  classical
  rw [Nat.card_congr (witnessEquiv width weight source),Nat.card_eq_fintype_card]
  simp only [Witnesses,Fintype.card_sigma,Fintype.card_pi]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.prod_congr rfl
  intro i _
  rw [← Nat.card_eq_fintype_card,threshold_count _ _ (number_lt _).le]

/-- The final formula is an actual list of clauses, with all auxiliary gates
and output pin included in the count. The constant 46 is a conservative
explicit charge for two prefix comparisons per literal pair. -/
theorem weighted_width_three (width : Fin r → ℕ)
    (weight : (i : Fin r) → Bool → (Fin (width i) → Bool)) (source : Expr (Fin r)) :
    ∃ (n : ℕ) (p : Program (BoolGate (Input width)) n) (out : Fin n),
      n = source.charge+46*(∑ i,width i)+14*r+3 ∧
      (DefinitionalCNF.withOutput p out).length ≤ 3*n+1 ∧
      (∀ c ∈ DefinitionalCNF.withOutput p out, c.length ≤ 3) ∧
      Nat.card {v : Input width ⊕ Fin n → Bool //
          DefinitionalCNF.Holds (DefinitionalCNF.withOutput p out) v} =
        ∑ x : Accepted source, ∏ i, number (weight i (x.val i)) := by
  obtain ⟨n,p,out,hsize,hval⟩ := expression_circuit (formula width weight source)
  refine ⟨n,p,out,hsize.trans (formula_charge width weight source),
    (DefinitionalCNF.output_size p out).1,(DefinitionalCNF.output_size p out).2,?_⟩
  rw [DefinitionalCNF.parsimonious_count]
  have he : {x : Input width → Bool // p.run (BoolGate.interpret x) out = true} =
      {x : Input width → Bool // (formula width weight source).eval x = true} := by
    congr 1
    funext x
    rw [hval]
  rw [he]
  exact witness_count width weight source

def literalExpr (l : DefinitionalCNF.Literal I) : Expr I :=
  if l.2 then .input l.1 else .not (.input l.1)

def clauseExpr : DefinitionalCNF.Clause I → Expr I
  | [] => .constant false
  | l::rest => .or (literalExpr l) (clauseExpr rest)

def sourceExpr (F : DefinitionalCNF.CNF I) : Expr I := all (F.map clauseExpr)

theorem literalExpr_eval (l : DefinitionalCNF.Literal I) (x : I → Bool) :
    (literalExpr l).eval x = DefinitionalCNF.literalValue x l := by
  rcases l with ⟨i,b⟩
  cases b <;> rfl

theorem clauseExpr_eval (C : DefinitionalCNF.Clause I) (x : I → Bool) :
    (clauseExpr C).eval x = DefinitionalCNF.clauseValue x C := by
  induction C with
  | nil => rfl
  | cons l C ih => simp [clauseExpr,Expr.eval,literalExpr_eval,ih,DefinitionalCNF.clauseValue]

theorem sourceExpr_eval (F : DefinitionalCNF.CNF I) (x : I → Bool) :
    (sourceExpr F).eval x = true ↔ DefinitionalCNF.Holds F x := by
  simp [sourceExpr,all_eval,clauseExpr_eval,DefinitionalCNF.Holds]

theorem literalExpr_charge (l : DefinitionalCNF.Literal I) : (literalExpr l).charge ≤ 2 := by
  rcases l with ⟨i,b⟩
  cases b <;> simp [literalExpr,Expr.charge]

theorem clauseExpr_charge (C : DefinitionalCNF.Clause I) :
    (clauseExpr C).charge ≤ 5*C.length+1 := by
  induction C with
  | nil => rfl
  | cons l C ih =>
    have hl := literalExpr_charge l
    simp only [clauseExpr,Expr.charge,List.length_cons]
    omega

theorem sourceExpr_charge (F : DefinitionalCNF.CNF I) :
    (sourceExpr F).charge ≤ 5*(F.map List.length).sum+3*F.length+1 := by
  induction F with
  | nil => rfl
  | cons C F ih =>
    have hC := clauseExpr_charge C
    change (clauseExpr C).charge+(sourceExpr F).charge+2 ≤ _
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

/-- The same actual compiler for numerical weights supplied as bounded
nonnegative integers. Their binary digits are computed by a public recursion. -/
theorem natural_weighted_width_three (width : Fin r → ℕ) (u : Fin r → Bool → ℕ)
    (hu : ∀ i b, u i b < 2^(width i)) (source : Expr (Fin r)) :
    ∃ (n : ℕ) (p : Program (BoolGate (Input width)) n) (out : Fin n),
      n = source.charge+46*(∑ i,width i)+14*r+3 ∧
      (DefinitionalCNF.withOutput p out).length ≤ 3*n+1 ∧
      (∀ c ∈ DefinitionalCNF.withOutput p out, c.length ≤ 3) ∧
      Nat.card {v : Input width ⊕ Fin n → Bool //
          DefinitionalCNF.Holds (DefinitionalCNF.withOutput p out) v} =
        ∑ x : Accepted source, ∏ i, u i (x.val i) := by
  have h := weighted_width_three width (fun i b => digits (width i) (u i b)) source
  simpa only [number_digits _ _ (hu _ _)] using h

theorem input_variable_count (width : Fin r → ℕ) (n : ℕ) :
    Fintype.card (Input width ⊕ Fin n) = r+(∑ i,width i)+n := by
  simp [Input,Fintype.card_sigma]

theorem weighted_count_bound (width : Fin r → ℕ)
    (weight : (i : Fin r) → Bool → (Fin (width i) → Bool)) (source : Expr (Fin r)) :
    (∑ x : Accepted source, ∏ i, number (weight i (x.val i))) ≤ 2^(r+∑ i,width i) := by
  classical
  have h := Fintype.card_le_of_injective
    (fun x : {x : Input width → Bool // (formula width weight source).eval x = true} => x.val)
    Subtype.val_injective
  rw [← Nat.card_eq_fintype_card,witness_count] at h
  simpa [Input,Fintype.card_sigma] using h

abbrev Models (F : DefinitionalCNF.CNF (Fin r)) :=
  {x : Fin r → Bool // DefinitionalCNF.Holds F x}

noncomputable instance modelsFintype (F : DefinitionalCNF.CNF (Fin r)) : Fintype (Models F) :=
  Fintype.ofFinite _

/-- A complete instance of M1 for an explicitly given source CNF. Counts are
over all declared variables, including unused ones. No normalization or
nonzero assumption on the two literal weights is imposed. -/
theorem cnf_weighted_width_three (width : Fin r → ℕ) (u : Fin r → Bool → ℕ)
    (hu : ∀ i b, u i b < 2^(width i)) (F : DefinitionalCNF.CNF (Fin r)) :
    ∃ (n : ℕ) (p : Program (BoolGate (Input width)) n) (out : Fin n),
      n ≤ 5*(F.map List.length).sum+3*F.length+46*(∑ i,width i)+14*r+4 ∧
      (DefinitionalCNF.withOutput p out).length ≤ 3*n+1 ∧
      (∀ c ∈ DefinitionalCNF.withOutput p out, c.length ≤ 3) ∧
      Nat.card {v : Input width ⊕ Fin n → Bool //
          DefinitionalCNF.Holds (DefinitionalCNF.withOutput p out) v} =
        ∑ x : Models F, ∏ i, u i (x.val i) := by
  classical
  obtain ⟨n,p,out,hn,hclauses,hwidth,hcount⟩ :=
    natural_weighted_width_three width u hu (sourceExpr F)
  refine ⟨n,p,out,?_,hclauses,hwidth,?_⟩
  · have hh := sourceExpr_charge F
    omega
  · rw [hcount]
    let e : Accepted (sourceExpr F) ≃ Models F :=
      Equiv.subtypeEquivRight (fun x => sourceExpr_eval F x)
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem unit_weights_recover (F : DefinitionalCNF.CNF (Fin r)) :
    (∑ _x : Models F, ∏ _i : Fin r, (1 : ℕ)) = Nat.card (Models F) := by
  classical
  simp [Nat.card_eq_fintype_card]

#print axioms input_variable_count
#print axioms weighted_count_bound
#print axioms cnf_weighted_width_three
#print axioms unit_weights_recover

#print axioms literalExpr_eval
#print axioms clauseExpr_eval
#print axioms sourceExpr_eval
#print axioms literalExpr_charge
#print axioms clauseExpr_charge
#print axioms sourceExpr_charge
#print axioms natural_weighted_width_three

#print axioms guard_correct
#print axioms guard_charge
#print axioms formula_correct
#print axioms formula_charge
#print axioms witnessEquiv
#print axioms witness_count
#print axioms weighted_width_three

end Paper7.WeightedCNF
