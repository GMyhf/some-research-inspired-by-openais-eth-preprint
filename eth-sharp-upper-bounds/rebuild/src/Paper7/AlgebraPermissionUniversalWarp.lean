import Paper7.AlgebraPermissionUniversalLocal

/-! After arbitrary realignment of the two ends, sum over the actual
target subdivision spins. Endpoints from distinct original edges can
then share the same new column. -/
namespace Paper7.PermissionUniversalWarp
open Finset NativeNetwork ExposedOrdinary PermissionUniversalSoft PermissionUniversalVertex PermissionUniversalLocal
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {E V U A R:Type} [Fintype E] [Fintype V] [Fintype U] [Fintype A] [CommRing R]
variable (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R) (pol:U→Bool)

noncomputable def port (c:R) (x:E×Bool→Bool) (v:V):R:=
  ∑b:OP own v→Bool,T v b*∏q:OP own v,kernel c (b q) (x q.val)

theorem port_value (v:V) (c:R) (x:E×Bool→Bool) (read:Edge (N:=network own T pol) (.inl v)→Bool)
    (ports:∀e:OP own v,read (oldPort own T pol v e)=x e.val):
    table (N:=network own T pol) (.inl v) c read=port own T c x v:=by
  classical
  let q:=oldPort own T pol v
  let h:=q.arrowCongr (Equiv.refl Bool)
  rw [table,←h.sum_comp,port];apply sum_congr rfl;intro z _
  congr 1
  · change T v (fun e=>extend (N:=network own T pol) (.inl v) (h z) (.inl e.val))=T v z
    apply congrArg;funext e
    change (if he:(network own T pol).left (.inl e.val)=.inl v then h z ⟨.inl e.val,he⟩ else false)=_
    rw [dif_pos (show (network own T pol).left (Sum.inl e.val)=Sum.inl v from congrArg Sum.inl e.property)]
    change z (q.symm (q e))=z e;rw [Equiv.symm_apply_apply]
  · rw [←q.prod_comp];apply prod_congr rfl;intro e _
    change kernel c (z (q.symm (q e))) (read (q e))=_
    rw [Equiv.symm_apply_apply,ports]

theorem all_rows (P:A×Bool≃E×Bool) (c:R) (x:A→Bool):
    (∏v,port own T c (fun q=>x (P.symm q).1) v)=∑z:E×Bool→Bool,weights own T z*
      ∏a:A,kernel c (z (P (a,false))) (x a)*kernel c (z (P (a,true))) (x a):=by
  classical
  unfold port;rw [Fintype.prod_sum,←(byVertex own).sum_comp]
  apply sum_congr rfl;intro z _;rw [prod_mul_distrib];congr 1
  let f (q:(v:V)×OP own v):R:=kernel c (z q.2.val) (x (P.symm q.2.val).1)
  change (∏v:V,∏e:OP own v,f ⟨v,e⟩)=_
  rw [←Fintype.prod_sigma,←(Equiv.sigmaFiberEquiv own).symm.prod_comp f]
  let g (q:E×Bool):R:=kernel c (z q) (x (P.symm q).1)
  change (∏e:E×Bool,g e)=_
  rw [←P.prod_comp g,Fintype.prod_prod_type]
  apply prod_congr rfl;intro a _;rw [Fintype.prod_bool]
  simp only [g,Equiv.symm_apply_apply];exact mul_comm _ _

theorem assemble (P:A×Bool≃E×Bool) (c:R):
    (∑x:A→Bool,∏v,port own T c (fun q=>x (P.symm q).1) v)=
      soft (fun z=>weights own T (fun q=>z (P.symm q))) (edge c):=by
  simp_rw [all_rows];rw [sum_comm,←shared]
  let h:=P.arrowCongr (Equiv.refl Bool)
  rw [←h.sum_comp]
  apply sum_congr rfl;intro z _
  change (∑x:A→Bool,weights own T _*_) = weights own T _*_
  rw [mul_sum];apply sum_congr rfl;intro x _
  congr 1;apply prod_congr rfl;intro a _
  change kernel c (z (P.symm (P (a,false)))) (x a)*kernel c (z (P.symm (P (a,true)))) (x a)=_
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

#print axioms port_value
#print axioms assemble
end Paper7.PermissionUniversalWarp
