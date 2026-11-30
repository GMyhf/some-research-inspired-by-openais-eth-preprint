import Paper7.AlgebraPermissionPositiveCircuit

/-! Extract the canonical positive and negative parts in degree d by
two actual homogeneous monotone circuits. Their physical gates, sign,
formal equality and the equality of all canceled coefficients are
properties of the original shared signed execution. -/
namespace Paper7.PermissionSignedComponent
open SharedCircuit MvPolynomial TreeDescent HomogeneousCompilation PermissionSignedDAG PermissionSignedParts
open scoped Classical
noncomputable section
variable {I K:Type}[Field K][LinearOrder K][IsStrictOrderedRing K]
variable {s:ℕ}(p:Program (ArithGate I K) s)(z:Fin s)(d:ℕ)
def emitted (h:Bool):Circuit K I Unit:=extract d (compile p).body ((compile p).port z h)
def poly (h:Bool):P I K:=(emitted p z d h).evalMap C X ()

theorem synthesis (h:Bool):
    PermissionPositiveCircuit.safe (emitted p z d h) ∧ (emitted p z d h).gates≤12*s*(d+1)^2 ∧
    poly p z d h=homogeneousComponent d (parts p z h):=by
  have eq:=congrFun (congrFun (actual p) z) h
  refine ⟨PermissionPositiveCircuit.extraction _ _ (monotone p) _,?_,?_⟩
  · exact (extract_cost ..).trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 2 (cost p)).trans_eq (by ring)))
  · exact (extract_polynomial ..).trans (congrArg (homogeneousComponent d) eq)

theorem nonnegative (h:Bool):Nonneg (poly p z d h):=
  PermissionPositiveCircuit.value _ (synthesis p z d h).1 X nonnegX ()

theorem homogeneous (h:Bool):(poly p z d h).IsHomogeneous d:=by
  rw [(synthesis p z d h).2.2]
  exact homogeneousComponent_mem d _

theorem difference_:poly p z d false-poly p z d true=homogeneousComponent d (p.formal.values X z):=by
  rw [(synthesis p z d false).2.2,(synthesis p z d true).2.2,←map_sub,difference]

theorem canceled (H:P I K)(assumption_:homogeneousComponent d (p.formal.values X z)=H)(m:I→₀ℕ)(absent:m∉H.support):
    (poly p z d false).coeff m=(poly p z d true).coeff m:=by
  have eq:=congrArg (fun q:P I K=>q.coeff m) ((difference_ p z d).trans assumption_)
  change coeff m (poly p z d false-poly p z d true)=coeff m H at eq
  rw [coeff_sub,notMem_support_iff.mp absent] at eq;exact sub_eq_zero.mp eq

theorem retained (H:P I K)(assumption_:homogeneousComponent d (p.formal.values X z)=H)(m:I→₀ℕ)(good:0<H.coeff m):
    m∈(poly p z d false).support:=by
  have eq:=congrArg (fun q:P I K=>q.coeff m) ((difference_ p z d).trans assumption_)
  change coeff m (poly p z d false-poly p z d true)=coeff m H at eq
  rw [coeff_sub] at eq
  exact mem_support_iff.mpr (ne_of_gt (by linarith only [good,eq,nonnegative p z d true m]))

#print axioms synthesis
#print axioms difference_
#print axioms canceled
#print axioms retained
end
end Paper7.PermissionSignedComponent
