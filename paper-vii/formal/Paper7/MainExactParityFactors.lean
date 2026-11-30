import Paper7.MainExactParityCircuit
import Paper7.MainParityEvaluation
import Paper7.MainScalarJets

/-! A factor begins with the actual list of monomial scopes. Repeated
monomials retain their integer multiplicity, and the original rational
indicator is substituted at this sum. -/
namespace Paper7.MainExactParity
open TreeDescent FiniteArithmetic HomogeneousCompilation Polynomial
open scoped BigOperators
variable {I S:Type} [CommRing S]

noncomputable def monomial (T:Finset I):Expr ℚ I:=finiteProd (fun x:T=>Expr.atom (.inl x.val))
noncomputable def poly : List (Finset I)→Expr ℚ I
  | []=>.atom (.inr 0)
  | t::ts=>.binary .add (monomial t) (poly ts)

theorem monomial_value (φ:ℚ→+*S) (x:I→S) (T:Finset I):
    (monomial T).evalMap φ x=∏i∈T,x i:=by
  rw [monomial,MainScalar.finiteProd_map]
  exact Finset.prod_attach T x
theorem poly_value (φ:ℚ→+*S) (x:I→S) (ts:List (Finset I)):
    (poly ts).evalMap φ x=(ts.map (fun T=>∏i∈T,x i)).sum:=by
  induction ts with
  | nil=>simp [poly,Expr.evalMap,Wire.evalMap]
  | cons t ts ih=>simp [poly,Expr.evalMap,Op.eval,monomial_value,ih]
theorem poly_cost (ts:List (Finset I)):
    (poly ts).ops=(ts.map Finset.card).sum+ts.length:=by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>simp [poly,Expr.ops,monomial,finiteProd_ops,ih];omega

noncomputable def factor (ts:List (Finset I)):Circuit ℚ I Unit:=.seq (poly ts).compile (evaluator ts.length)

theorem factor_value (φ:ℚ→+*S) (x:I→S) (ts:List (Finset I)):
    (factor ts).evalMap φ x ()=(indicator ts.length).eval₂ φ ((ts.map (fun T=>∏i∈T,x i)).sum):=by
  have e:(poly ts).compile.evalMap φ x=fun _=> (ts.map (fun T=>∏i∈T,x i)).sum:=by
    funext u;cases u;rw [expr_compile,poly_value]
  change (evaluator ts.length).evalMap φ _ ()=_
  rw [e,evaluator_value]

theorem factor_cost (ts:List (Finset I)):(factor ts).gates=(ts.map Finset.card).sum+5*ts.length:=by
  change (poly ts).compile.gates+(evaluator ts.length).gates=_
  rw [Expr.compile_ops,poly_cost,evaluator_cost];omega

theorem factor_bound (ts:List (Finset I)) (k:ℕ) (w:∀t∈ts,t.card≤k):(factor ts).gates≤(k+5)*ts.length:=by
  have charge:(ts.map Finset.card).sum≤k*ts.length:=by
    induction ts with
    | nil=>simp
    | cons t ts ih=>
      have a:=w t (by simp);have b:=ih (fun y hy=>w y (by simp [hy]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ];omega
  rw [factor_cost,Nat.add_mul];omega

noncomputable def original (ts:List (Finset I)):MvPolynomial I ℚ:=
  (indicator ts.length).eval₂ MvPolynomial.C (MainParity.equation ts)

theorem computes (ts:List (Finset I)):(factor ts).evalMap MvPolynomial.C MvPolynomial.X ()=original ts:=
  factor_value .. 

theorem original_degree (ts:List (Finset I)) (k:ℕ) (w:∀t∈ts,t.card≤k):
    (original ts).totalDegree≤k*ts.length:=by
  classical
  have eqd:(MainParity.equation ts).totalDegree≤k:=by
    induction ts with
    | nil=>simp [MainParity.equation]
    | cons t ts ih=>
      have a:=w t (by simp);have b:=ih (fun y hy=>w y (by simp [hy]))
      change ((∏i∈t,MvPolynomial.X (R:=ℚ) i)+MainParity.equation ts).totalDegree≤k
      apply (MvPolynomial.totalDegree_add ..).trans (max_le _ b)
      apply (MvPolynomial.totalDegree_finset_prod ..).trans
      simpa using a
  rw [original,eval₂_eq_sum]
  unfold Polynomial.sum
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j hj
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C,zero_add]
  have deg: j≤ts.length:=by simpa only [indicator_degree] using le_natDegree_of_mem_supp _ hj
  exact (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul deg eqd).trans_eq (Nat.mul_comm ..))

theorem original_boolean [DecidableEq I] (ts:List (Finset I)) (a:Finset I):
    MvPolynomial.eval (MainDifferences.point a) (original ts)=
      if Even (MainParity.monomialCount ts a) then 1 else 0:=by
  have he:(MvPolynomial.eval (MainDifferences.point a)) (original ts)=
      (indicator ts.length).eval (MainParity.monomialCount ts a:ℚ):=by
    unfold original
    rw [Polynomial.hom_eval₂,MainParity.equation_bits]
    exact congrArg (fun f=>Polynomial.eval₂ f _ _) (by ext a;simp)
  have ub:MainParity.monomialCount ts a≤ts.length:=List.length_filter_le ..
  rw [he,indicator_values ts.length _ ub]
  by_cases h:Even (MainParity.monomialCount ts a)
  · simp [h,h.neg_one_pow]
  · simp [h,(Nat.not_even_iff_odd.mp h).neg_one_pow]

end Paper7.MainExactParity
#print axioms Paper7.MainExactParity.computes
#print axioms Paper7.MainExactParity.original_boolean
#print axioms Paper7.MainExactParity.original_degree
