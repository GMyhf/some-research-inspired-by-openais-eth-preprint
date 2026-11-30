import Paper7.MainExactParitySchedule
import Paper7.MainExactParityJetGraph
import Paper7.CircuitFamily
import Paper7.MainScalarGroups

/-! Realize each local factor on the original replaced incidence arguments.
The shared Newton evaluator is applied after computing its monomial count. -/
namespace Paper7.MainExactParity.Local
open TreeDescent HomogeneousCompilation FiniteArithmetic Polynomial MainGroups MainMeasurements MainScalar
open scoped BigOperators Polynomial
variable {V F A:Type} {I:F→Type} [Fintype V] [DecidableEq V] [CommRing A] [Algebra ℚ A]

noncomputable def sumRows (row:(Σ f,I f)→V→ℚ[X]) (t:ℚ) (U B:Finset V) (f:F):
    List (Finset (I f))→Expr ℚ[X] Empty
  | []=>.atom (.inr 0)
  | S::ts=>.binary .add (finiteProd (fun i:S=>rowArg (row ⟨f,i.val⟩) t U B)) (sumRows row t U B f ts)

theorem sumRows_value (row:(Σ f,I f)→V→ℚ[X]) (t:ℚ) (U B:Finset V) (f:F) (ts:List (Finset (I f))):
    (sumRows row t U B f ts).evalMap (mapRingHom (algebraMap ℚ A)) Empty.elim=
      (ts.map (fun S=>∏j∈S,argument (R:=A) row t U B ⟨f,j⟩)).sum:=by
  induction ts with
  | nil=>simp [sumRows,Expr.evalMap,Wire.evalMap]
  | cons T ts ih=>
    have eq:(Empty.elim:Empty→A[X])=fun u=>C ((Empty.elim:Empty→A) u):=by funext e;exact e.elim
    simp only [sumRows,Expr.evalMap,Op.eval,finiteProd_map,List.map_cons,List.sum_cons,ih]
    rw [eq];simp only [rowArg_eval]
    exact congrArg (·+_) (Finset.prod_coe_sort T (fun j=>argument (R:=A) row t U B ⟨f,j⟩))

omit [DecidableEq V] in
theorem sumRows_cost (row:(Σ f,I f)→V→ℚ[X]) (t:ℚ) (U B:Finset V) (f:F) (ts:List (Finset (I f))):
    (sumRows row t U B f ts).ops≤(ts.map Finset.card).sum*(2*Fintype.card V+2)+ts.length:=by
  induction ts with
  | nil=>simp [sumRows,Expr.ops]
  | cons T ts ih=>
    have h:=prod_bound (fun i:T=>rowArg (I:=Empty) (row ⟨f,i.val⟩) t U B)
      (2*Fintype.card V+1) (fun i=>rowArg_cost ..)
    simp only [Fintype.card_coe,Nat.add_assoc,Nat.reduceAdd] at h
    simp only [sumRows,Expr.ops,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul]
    omega

theorem original_eval {B:Type} [CommRing B] {J:Type} (φ:ℚ→+*B) (x:J→B) (ts:List (Finset J)):
    MvPolynomial.eval₂Hom φ x (original ts)=(indicator ts.length).eval₂ φ ((ts.map (fun S=>∏i∈S,x i)).sum):=by
  rw [original,Polynomial.hom_eval₂]
  have co:(MvPolynomial.eval₂Hom φ x).comp MvPolynomial.C=φ:=by ext;simp
  rw [co]
  congr 1
  change (MvPolynomial.eval₂Hom φ x) (MainParity.equation ts)=_
  rw [MainParity.equation,map_list_sum,List.map_map]
  simp only [Function.comp_def,map_prod,MvPolynomial.eval₂Hom_X']

noncomputable def factorGraph (row:(Σ f,I f)→V→ℚ[X]) (t:ℚ) (U B:Finset V) (f:F) (ts:List (Finset (I f))):
    Circuit ℚ[X] Empty Unit:=.seq (sumRows row t U B f ts).compile (JetGraph.promote C (evaluator ts.length))

theorem factorGraph_value (terms:∀f,List (Finset (I f))) (row:(Σ f,I f)→V→ℚ[X]) (t:ℚ) (U B:Finset V) (f:F):
    (factorGraph row t U B f (terms f)).evalMap (mapRingHom (algebraMap ℚ A)) Empty.elim ()=
    MvPolynomial.eval₂Hom C (fun i=>argument (R:=A) row t U B ⟨f,i⟩) (localFactor terms f):=by
  let c:=(mapRingHom (algebraMap ℚ A)).comp (C:ℚ→+*ℚ[X])
  have same:c=(C:A→+*A[X]).comp (algebraMap ℚ A):=by
    apply RingHom.ext;intro a
    change (C a).map (algebraMap ℚ A)=C _
    exact Polynomial.map_C ..
  let y:=((terms f).map (fun S=>∏j∈S,argument (R:=A) row t U B ⟨f,j⟩)).sum
  have input:(sumRows row t U B f (terms f)).compile.evalMap (mapRingHom (algebraMap ℚ A)) Empty.elim=fun _=>y:=by
    funext u;cases u;exact (expr_compile ..).trans (sumRows_value ..)
  unfold factorGraph
  change (JetGraph.promote C _).evalMap _ _ ()=_
  rw [input,JetGraph.promote_value,evaluator_value]
  change (indicator _).eval₂ c y=_
  rw [same,localFactor,MvPolynomial.eval₂Hom_map_hom,original_eval]
  
omit [DecidableEq V] in
theorem factorGraph_cost (row:(Σ f,I f)→V→ℚ[X]) (t:ℚ) (U B:Finset V) (f:F) (ts:List (Finset (I f))):
    (factorGraph row t U B f ts).gates≤(ts.map Finset.card).sum*(2*Fintype.card V+2)+5*ts.length:=by
  change (sumRows row t U B f ts).compile.gates+(JetGraph.promote C (evaluator ts.length)).gates≤_
  rw [Expr.compile_ops,JetGraph.promote_cost,evaluator_cost]
  have h:=sumRows_cost row t U B f ts;omega

end Paper7.MainExactParity.Local
#print axioms Paper7.MainExactParity.Local.factorGraph_value
