import Paper7.MainScalarTuple
import Paper7.MainCNFFactors

/-! The ordinary CNF source builds each local marked group as an explicit
polynomial-valued addition/multiplication expression. An incidence argument
is expanded into individual physical rows, and every literal and clause
factor is charged. Rational constants come only from those univariate rows
and their shifted coefficients. -/

namespace Paper7.MainScalar
open scoped BigOperators Polynomial
open Polynomial TreeDescent FiniteArithmetic MainGroups MainMeasurements DefinitionalCNF

variable {V I A:Type} [Fintype V] [DecidableEq V] [CommRing A] [Algebra ℚ A]

noncomputable def rowArg (a:V→ℚ[X]) (t:ℚ) (U B:Finset V) : Expr ℚ[X] I :=
  .binary .add (finiteSum (fun v:U => .atom (.inr (C ((a v).eval t)))))
    (finiteSum (fun v:B => .atom (.inr ((taylor t (a v)).divX*X))))

omit [DecidableEq V] in
theorem rowArg_cost (a:V→ℚ[X]) (t:ℚ) (U B:Finset V) :
    (rowArg (I := I) a t U B).ops≤2*Fintype.card V+1 := by
  unfold rowArg
  simp only [Expr.ops,finiteSum_ops,Finset.sum_const_zero,zero_add,Fintype.card_coe]
  have f := Finset.card_le_univ U
  have g := Finset.card_le_univ B
  omega

theorem rowArg_eval {F:Type} {S:F→Type} (a:(Σf,S f)→V→ℚ[X]) (i:Σf,S f) (t:ℚ) (U B:Finset V) (x:I→A) :
    (rowArg (a i) t U B).evalMap (mapRingHom (algebraMap ℚ A)) (fun u => C (x u))=argument a t U B i := by
  let z := algebraMap ℚ A
  have shift (p:ℚ[X]) : (taylor t p).divX.map z=(taylor (z t) (p.map z)).divX := by
    ext j
    simp only [coeff_map,coeff_divX]
    exact MainHermite.map_taylor_coeff z t p _
  change _=MainJets.evaluateAux B (MainJets.argument (castRows a i) (z t) U)
  rw [MainJets.evaluate_argument]
  change (rowArg _ _ _ _).evalMap (mapRingHom z) _=_
  simp only [rowArg,Expr.evalMap,Op.eval,finiteSum_map,Wire.evalMap,Sum.elim_inr,coe_mapRingHom,
    Polynomial.map_C,Polynomial.map_mul,Polynomial.map_X,shift]
  congr 1
  · rw [map_sum]
    let val (j:V) : A[X] := C (z ((a i j).eval t))
    change (∑j:U,val j.val)=_
    rw [Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro j _
    simp [val,castRows,z,eval_map]
  · exact Finset.sum_coe_sort B (fun j => (taylor (z t) ((a i j).map z)).divX*X)

noncomputable def complement (e:Expr ℚ[X] I) : Expr ℚ[X] I :=
  .binary .add (.atom (.inr 1)) (.binary .mul (.atom (.inr (-1))) e)

theorem complement_value {S:Type} [CommRing S] (f:ℚ[X]→+*S) (x:I→S) (e:Expr ℚ[X] I) :
    (complement e).evalMap f x=1-e.evalMap f x := by simp [complement,Expr.evalMap,Wire.evalMap,Op.eval,sub_eq_add_neg]

theorem complement_ops (e:Expr ℚ[X] I) : (complement e).ops=e.ops+2 := by simp [complement,Expr.ops]

noncomputable def factorExpr (C0:CNF V) (a:(Σ f,MainCNF.Inputs C0 f)→V→ℚ[X]) (t:ℚ) (U B:Finset V)
    (f:Fin C0.length) : Expr ℚ[X] I :=
  complement (finiteProd (fun j:MainCNF.Inputs C0 f =>
    let arg := rowArg (a ⟨f,j⟩) t U B
    if C0[f.val][j.val].2 then complement arg else arg))

omit [DecidableEq V] in
theorem factor_cost (C0:CNF V) (a:(Σ f,MainCNF.Inputs C0 f)→V→ℚ[X]) (t:ℚ) (U B:Finset V)
    (f:Fin C0.length) (w:ℕ) (hw:C0[f.val].length≤w) :
    (factorExpr (I := I) C0 a t U B f).ops≤w*(2*Fintype.card V+4)+2 := by
  rw [factorExpr,complement_ops]
  have localBound (j:MainCNF.Inputs C0 f) :
      (if C0[f.val][j.val].2 then complement (rowArg (I := I) (a ⟨f,j⟩) t U B) else rowArg (a ⟨f,j⟩) t U B).ops≤2*Fintype.card V+3 := by
    have h := rowArg_cost (I := I) (a ⟨f,j⟩) t U B
    split
    · rw [complement_ops]; omega
    · omega
  have bound := prod_bound _ _ localBound
  simp only [MainCNF.Inputs,Fintype.card_fin] at bound
  have count := Nat.mul_le_mul_right (2*Fintype.card V+4) hw
  exact Nat.add_le_add_right (bound.trans count) 2

theorem factor_eval (C0:CNF V) (a:(Σ f,MainCNF.Inputs C0 f)→V→ℚ[X]) (t:ℚ) (U B:Finset V)
    (f:Fin C0.length) (x:I→A) :
    (factorExpr C0 a t U B f).evalMap (mapRingHom (algebraMap ℚ A)) (fun u => C (x u))=
      MvPolynomial.eval₂Hom C (fun j => argument a t U B ⟨f,j⟩) (MainCNF.factors C0 f) := by
  simp only [factorExpr,complement_value,finiteProd_map,MainCNF.factors,MainCNF.clausePoly,map_sub,map_one,map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  unfold MainCNF.reject
  split <;> simp [complement_value,rowArg_eval]

noncomputable def groupExpr (C0:CNF V) (L:Layout V (Fin C0.length)) (a:(Σ f,MainCNF.Inputs C0 f)→V→ℚ[X]) (t:ℚ)
    (B:Finset V) (g:Fin L.ng) (x:layoutBits L) : Expr ℚ[X] (V×Bool) :=
  .binary .mul (finiteProd (fun v:Fin (L.size g) => .atom (.inl (L.coords ⟨g,v⟩,decide (v∈x g)))))
    (finiteProd (fun f:(Finset.univ.filter (fun f => L.owner f=g):Finset (Fin C0.length)) =>
      factorExpr C0 a t (joinBits L.coords x) B f.val))

omit [DecidableEq V] in
theorem group_cost (C0:CNF V) (L:Layout V (Fin C0.length)) (a:(Σ f,MainCNF.Inputs C0 f)→V→ℚ[X]) (t:ℚ)
    (B:Finset V) (g:Fin L.ng) (x:layoutBits L) (w:ℕ) (h:∀c∈C0,c.length≤w) :
    (groupExpr C0 L a t B g x).ops≤L.size g+C0.length*(w*(2*Fintype.card V+4)+3)+1 := by
  unfold groupExpr
  simp only [Expr.ops,finiteProd_ops,Finset.sum_const_zero,zero_add,Fintype.card_fin]
  let fs := Finset.univ.filter (fun f => L.owner f=g)
  have count : Fintype.card fs≤C0.length := by simpa [Fintype.card_coe] using Finset.card_le_univ fs
  have each (f:fs) := factor_cost (I := V×Bool) C0 a t (joinBits L.coords x) B f.val w (h _ (List.getElem_mem ..))
  have total := Finset.sum_le_sum (s := Finset.univ) (fun f _ => each f)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at total
  change L.size g+((∑f:fs,(factorExpr C0 a t (joinBits L.coords x) B f.val).ops)+Fintype.card fs)+1≤_
  nlinarith [Nat.mul_le_mul_right (w*(2*Fintype.card V+4)+3) count]

theorem group_eval (C0:CNF V) (L:Layout V (Fin C0.length)) (a:(Σ f,MainCNF.Inputs C0 f)→V→ℚ[X]) (t:ℚ)
    (B:Finset V) (g:Fin L.ng) (x:layoutBits L) (w:V×Bool→A) :
    (groupExpr C0 L a t B g x).evalMap (mapRingHom (algebraMap ℚ A)) (fun u => C (w u))=
      groupValue L a t (MainCNF.factors C0) (fun v b => w (v,b)) B g x := by
  simp only [groupExpr,Expr.evalMap,Op.eval,finiteProd_map,Wire.evalMap,Sum.elim_inl,
    factor_eval,groupValue,map_prod]
  congr 1
  exact Finset.prod_coe_sort (Finset.univ.filter (fun f => L.owner f=g))
    (fun f => MvPolynomial.eval₂Hom C (fun i => argument a t (joinBits L.coords x) B ⟨f,i⟩) (MainCNF.factors C0 f))

end Paper7.MainScalar

#print axioms Paper7.MainScalar.group_cost
#print axioms Paper7.MainScalar.group_eval
