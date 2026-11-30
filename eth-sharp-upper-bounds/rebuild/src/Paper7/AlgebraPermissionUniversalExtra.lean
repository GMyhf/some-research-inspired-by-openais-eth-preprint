import Paper7.AlgebraPermissionUniversalSoft

/-! Exactly one power of two for each real independent column which is
unused by the hard row contraction of the selected group. -/
namespace Paper7.PermissionUniversalExtra
open Finset
open scoped BigOperators Classical
attribute [local instance] Classical.propDecidable
variable {E C R:Type} [Fintype E] [Fintype C] [CommRing R] (cut:E↪C)
abbrev Rest:={w:C // w∉Set.range cut}
noncomputable def split:(E⊕Rest cut)≃C:=
  (Equiv.sumCongr (Equiv.ofInjective _ cut.injective) (Equiv.refl _)).trans (Equiv.sumCompl (·∈Set.range cut))
noncomputable def words:((E→Bool)×(Rest cut→Bool)) ≃ (C→Bool):=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans ((split cut).arrowCongr (Equiv.refl _))

omit [Fintype C] in
theorem selected (x:E→Bool) (y:Rest cut→Bool) (e:E):words cut (x,y) (cut e)=x e:=by
  change Sum.elim x y ((split cut).symm (split cut (.inl e)))=x e
  rw [Equiv.symm_apply_apply];rfl

theorem count (f:(E→Bool)→R):
    (∑x:C→Bool,f (fun e=>x (cut e)))=(2:R)^(Fintype.card C-Fintype.card E)*∑z:E→Bool,f z:=by
  rw [←(words cut).sum_comp,Fintype.sum_prod_type,mul_sum]
  have card:=Fintype.card_congr (split cut);rw [Fintype.card_sum] at card
  apply sum_congr rfl;intro z _
  simp only [selected,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  rw [show Fintype.card C-Fintype.card E=Fintype.card (Rest cut) by omega]

theorem ones (f:C→R) (rest:∀w,w∉Set.range cut→f w=1):
    (∏w,f w)=∏e,f (cut e):=by
  rw [←(split cut).prod_comp f,Fintype.prod_sum_type]
  change (∏e,f (cut e))*(∏w:Rest cut,f w.val)=_
  have eq:(∏w:Rest cut,f w.val)=1:=prod_eq_one (fun w _=>rest w.val w.property)
  rw [eq,mul_one]

#print axioms count
end Paper7.PermissionUniversalExtra
