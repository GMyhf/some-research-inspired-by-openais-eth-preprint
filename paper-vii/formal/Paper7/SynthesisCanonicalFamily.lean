import Paper7.SynthesisCanonicalShared
import Paper7.HamiltonianProjectionMembership
import Paper7.AlgebraSwitchRing

/-! The loopless source (all N ≥ 2) yields the usual HC family, with the
singleton index supplied by its single variable. -/
noncomputable section
namespace Paper7.Synthesis.CanonicalCycle
open TreeDescent MvPolynomial PermanentEncoding HamiltonianUniversal HamiltonianPolynomial AlgebraicFamilies
open scoped Classical BigOperators
variable {K:Type} [Field K]

def loop_iso (j:ℕ):Supported (HCSwitch.loopless (j+2))≃Supported (graph (j+1)) where
  toFun f:=⟨⟨f.val.val,fun _=>rfl⟩,f.property⟩
  invFun f:=⟨⟨f.val.val,fun i=>decide_eq_true (f.property.apply_ne Set.nontrivial_univ (Set.mem_univ i)).symm⟩,f.property⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem loop_value (j:ℕ) (x:Fin (j+2)×Fin (j+2)→K):
    polynomial (HCSwitch.loopless (j+2)) x=polynomial (graph (j+1)) x:=by
  unfold polynomial
  apply Fintype.sum_equiv (loop_iso j)
  intro _;rfl

theorem loop_symbolic (j:ℕ):
    polynomial (HCSwitch.loopless (j+2)) (X (R:=K))=(HC K).polynomial (j+1):=by
  change HamiltonianPolynomial.polynomial _ _=HamiltonianPolynomial.polynomial _ _
  unfold HamiltonianPolynomial.polynomial
  apply Fintype.sum_equiv (loop_iso j)
  intro _;rfl

private theorem eq_at_one (a b:Fin (0+1)):a=b:=(Fin.eq_zero a).trans (Fin.eq_zero b).symm

def one : Supported (graph 0):=⟨⟨1,fun _=>rfl⟩,Equiv.Perm.isCycleOn_one.mpr (fun x _ y _=>eq_at_one x y)⟩

theorem singleton_value:((HC K).polynomial 0)=X (0,0):=by
  letI:Unique (Supported (graph 0)):=⟨⟨one⟩,fun f=>Subtype.ext (Subtype.ext (Equiv.ext (fun _=>eq_at_one ..)))⟩
  change (∑f:Supported (graph 0),∏i,X (R:=K) (i,f.val.val i))=_
  rw [Fintype.sum_unique,Fin.prod_univ_one];rfl

def singleton:Circuit K (Fin (0+1)×Fin (0+1)) Unit:=.wiring fun _=>.inl (0,0)

/-- A nonuniform canonicalizer has to be multilinear and right on every
assignment of every actual pinned formula. -/
theorem vp (c:∀j,Circuit K (Edge (HCSwitch.loopless (j+2))) Unit)
    (small:PolynomialBounds.Bounded (fun j=>(c j).gates))
    (multi:∀j e,((c j).evalMap C X ()).degreeOf e≤1)
    (correct:∀j (x:Edge (HCSwitch.loopless (j+2))→Bool),eval (fun e=>if x e then (1:K) else 0)
      ((c j).evalMap C X ())=(count (HCSwitch.loopless (j+2)) 0 x:K)):
    VP (HC K):=by
  choose result fee sem using fun j=>shared (HCSwitch.loopless (j+2)) 0 (c j) (multi j) (correct j)
  let output:∀n,Circuit K ((HC K).Var n) Unit:=fun n=>match n with
    | 0=>singleton
    | j+1=>result j
  obtain ⟨A,d,cost⟩:=small
  refine ⟨HamiltonianMembership.pfamily,output,⟨18*A,d+2,?_⟩,?_⟩
  · rintro (_|j)
    · exact Nat.zero_le _
    · change (result j).gates≤_
      have le:=fee j
      have raise: (j+1)^d≤(j+1+1)^d:=Nat.pow_le_pow_left (by omega) d
      have base: (j+2+1)^2≤9*(j+1+1)^2:=by
        calc _≤(3*(j+1+1))^2:=Nat.pow_le_pow_left (by omega) 2
             _=_:=by ring
      have end_:2*(j+2+1)^2*(c j).gates≤2*(9*(j+1+1)^2)*(A*(j+1+1)^d):=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ base) ((cost j).trans (Nat.mul_le_mul_left _ raise))
      have rearr:2*(9*(j+1+1)^2)*(A*(j+1+1)^d)=(18*A)*(j+1+1)^(d+2):=by rw [pow_add];ring
      exact le.trans (end_.trans_eq rearr)
  · rintro (_|j)
    · exact singleton_value.symm
    · exact (sem j).trans (loop_symbolic j)

end Paper7.Synthesis.CanonicalCycle
#print axioms Paper7.Synthesis.CanonicalCycle.loop_symbolic
#print axioms Paper7.Synthesis.CanonicalCycle.vp
