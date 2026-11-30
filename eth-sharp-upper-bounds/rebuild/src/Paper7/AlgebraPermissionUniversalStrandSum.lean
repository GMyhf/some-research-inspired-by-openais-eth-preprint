import Paper7.AlgebraPermissionUniversalFiller

/-! Three disjoint physical spin sets. Their unused, hard-edge, and
checked filler contributions factor with their true finite counts. -/
namespace Paper7.PermissionUniversalStrandSum
open Finset
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {E A F W R:Type} [Fintype E] [Fintype A] [Fintype F] [Fintype W] [CommRing R]
  (J:(E⊕(A⊕F))≃W)

def assemble:((E→Bool)×(A→Bool)×(F→Bool))≃(W→Bool) where
  toFun z w:=(J.symm w).elim z.1 (Sum.elim z.2.1 z.2.2)
  invFun x:=(fun e=>x (J (.inl e)),fun a=>x (J (.inr (.inl a))),fun f=>x (J (.inr (.inr f))))
  left_inv z:=by simp
  right_inv x:=by
    funext w;obtain ⟨e|a|f,rfl⟩:=J.surjective w <;> simp

theorem three (f:(A→Bool)→R) (t:(F→Bool)→R):
    (∑x:W→Bool,f (fun a=>x (J (.inr (.inl a))))*t (fun y=>x (J (.inr (.inr y)))))=
      (2:R)^(Fintype.card E)*(∑a,f a)*(∑y,t y):=by
  rw [←(assemble J).sum_comp,Fintype.sum_prod_type]
  simp only [assemble,Equiv.coe_fn_mk,Equiv.symm_apply_apply,Sum.elim_inr,Sum.elim_inl,Fintype.sum_prod_type,
    sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_assoc,Finset.sum_mul];simp_rw [Finset.mul_sum]

#print axioms three
end Paper7.PermissionUniversalStrandSum
