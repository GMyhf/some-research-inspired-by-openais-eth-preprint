import Paper7.CNFArithmeticWitness

namespace Paper7.CNFWitnessDegree

open TreeDescent HomogeneousCompilation FiniteArithmetic CNFArithmeticWitness MvPolynomial
open scoped BigOperators Classical

variable {I V K A : Type} [Field K] [Fintype I]

theorem not_degree (e : Expr K A) :
    ((notE e).evalMap C X).totalDegree≤(e.evalMap C X).totalDegree := by
  rw [notE_value]
  exact (totalDegree_sub _ _).trans (by simp)

theorem product_degree (es : List (Expr K A)) :
    ((listProd es).evalMap C X).totalDegree≤(es.map (fun e => (e.evalMap C X).totalDegree)).sum := by
  rw [listProd_value]
  simpa only [List.map_map,Function.comp_def] using totalDegree_list_prod (es.map (fun e => e.evalMap C X))

omit [Fintype I] in
theorem literal_degree (l : V×Bool) :
    ((falseLiteral (I:=I) (R:=K) l).evalMap C X).totalDegree≤1 := by
  cases h : l.2
  · simp [falseLiteral,h,Expr.evalMap,Wire.evalMap]
  · simp only [falseLiteral,h,if_true]
    exact (not_degree _).trans (by simp [Expr.evalMap,Wire.evalMap])

omit [Fintype I] in
theorem clause_degree (c : DefinitionalCNF.Clause V) :
    ((clause (I:=I) (R:=K) c).evalMap C X).totalDegree≤c.length := by
  apply (not_degree _).trans
  apply (product_degree _).trans
  have hh : ((c.map (falseLiteral (I:=I) (R:=K))).map (fun e => (e.evalMap C X).totalDegree)).sum≤c.length := by
    induction c with
    | nil => simp
    | cons l ls ih =>
      have hl := literal_degree (I:=I) (K:=K) l
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  exact hh

omit [Fintype I] in
theorem formula_degree (F : DefinitionalCNF.CNF V) :
    ((formula (I:=I) (R:=K) F).evalMap C X).totalDegree≤literals F := by
  apply (product_degree _).trans
  induction F with
  | nil => simp [literals]
  | cons c F ih =>
    have hc := clause_degree (I:=I) (K:=K) c
    simp only [List.map_cons,List.sum_cons,literals] at ih ⊢
    omega

omit [Fintype I] in
theorem choice_degree (mark : I → V) (i : I) :
    ((choice (R:=K) mark i).evalMap C X).totalDegree≤2 := by
  have he : (choice (R:=K) mark i).evalMap C X=
      (1-(X (.inr (mark i)) : MvPolynomial (Input I V) K))*X (Sum.inl (i,false))+
        X (Sum.inr (mark i))*X (Sum.inl (i,true)) := by
    simp [choice,Expr.evalMap,Wire.evalMap,Op.eval,notE,sub_eq_add_neg]
  rw [he]
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_mul _ _).trans
    have hh := totalDegree_sub (1 : MvPolynomial (Input I V) K) (X (.inr (mark i)))
    simp only [totalDegree_one,totalDegree_X,max_eq_right (by omega : 0≤1)] at hh
    simpa only [totalDegree_X] using Nat.add_le_add_right hh 1
  · exact (totalDegree_mul _ _).trans (by simp)

theorem degree (F : DefinitionalCNF.CNF V) (mark : I → V) :
    ((witness (R:=K) F mark).compile.evalMap C X ()).totalDegree≤literals F+2*Fintype.card I := by
  rw [expr_compile]
  simp only [witness,Expr.evalMap,Op.eval,MainScalar.finiteProd_map]
  apply (totalDegree_mul _ _).trans
  apply Nat.add_le_add (formula_degree F)
  apply (totalDegree_finset_prod _ _).trans
  calc
    _≤∑ _i : I, 2 := Finset.sum_le_sum (fun i _ => choice_degree mark i)
    _=_ := by simp [Nat.mul_comm]

#print axioms degree

end Paper7.CNFWitnessDegree
