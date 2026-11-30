import Paper7.AlgebraPermissionBridgeOraclePlan

/-! Unknown numerical components occupy only genuinely marked vertices.
Marks and positions belong to the proof of the bound and are absent from
the input to the executable oracle planner. -/
namespace Paper7.PermissionBridgeMarked
open Finset PermissionBridgeReach PermissionBridgeCycles PermissionBridgeFind PermissionBridgeSplit PermissionBridgeLayout
  PermissionBridgeLeaf PermissionBridgeQuery

variable {V:Type} [Fintype V] [LinearOrder V] (G:Graph V) (level:V→ℕ)(marked:V→Bool)

structure Partial : Prop where
  thin:∀t x y z w,level x≤t→t<level y→level z≤t→t<level w→shadow G x y=true→shadow G z w=true→x=z ∧ y=w
  blocks:∀j,Small level j ∨ Nonempty (Layer G level j) ∨ (∀x,level x=j→marked x=true)

variable (law:Partial G level marked)

include law in
omit [LinearOrder V] in
theorem inherit {W:Type} [Fintype W] [LinearOrder W](e:W↪V):Partial (fun x y=>G (e x) (e y)) (level ∘ e) (marked ∘ e):=by
  refine ⟨fun t x y z w h1 h2 h3 h4 h5 h6=>?_,?_⟩
  · obtain ⟨xx,yy⟩:=law.thin t (e x) (e y) (e z) (e w) h1 h2 h3 h4 h5 h6
    exact ⟨e.injective xx,e.injective yy⟩
  · intro j;rcases law.blocks j with size|existsPart|all
    · left;refine (card_le_card_of_injOn e (fun x hx=>?_) e.injective.injOn).trans size
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    · obtain ⟨part⟩:=existsPart
      exact Or.inr (Or.inl ⟨⟨part.first ∘ e,part.last ∘ e,fun x y=>part.noIncoming (e x) (e y),fun x y=>part.noOutgoing (e x) (e y),
        fun x y h1 h2 ne=>part.internal (e x) (e y) h1 h2 (e.injective.ne ne)⟩⟩)
    · exact Or.inr (Or.inr (fun x=>all (e x)))

include law in
theorem unknown (a d:V) (raw:leaf G a d=none) (stuck:find G=none):∀x,marked x=true:=by
  have all:component (shadow G) a=univ:=(of_decide_eq_true (PermissionBridgeLeaf.unknown G a d raw).1).1
  have const_(x:V):level x=level a:=by
    by_contra ne
    have hit:∃u v,isBridge G u v=true:=by
      rcases lt_or_gt_of_ne ne with h|h
      · exact PermissionBridgeDetection.detects_of_thin G level law.thin a all (level x) x a le_rfl h
      · exact PermissionBridgeDetection.detects_of_thin G level law.thin a all (level a) a x le_rfl h
    obtain ⟨u,v,yes⟩:=hit;rw [PermissionBridgeFind.absent G stuck u v] at yes;contradiction
  rcases law.blocks (level a) with small|layer|within
  · have geometry:Shape G level:=⟨law.thin,fun j=>by
      by_cases eq:j=level a
      · exact Or.inl (eq ▸ small)
      · left;unfold PermissionBridgeLayout.Small;simp [const_,Ne.symm eq]⟩
    exact (one_block G level geometry a d _ const_ raw).elim
  · have geometry:Shape G level:=⟨law.thin,fun j=>by
      by_cases eq:j=level a
      · exact Or.inr (eq ▸ layer)
      · left;unfold PermissionBridgeLayout.Small;simp [const_,Ne.symm eq]⟩
    exact (one_block G level geometry a d _ const_ raw).elim
  · exact fun x=>within x (const_ x)

def mass {V:Type} [Fintype V](bad:V→Bool):ℕ:=Fintype.card {x:V // bad x=true}

omit [LinearOrder V] in
theorem full (h:∀x,marked x=true):mass marked=Fintype.card V:=Fintype.card_congr (Equiv.subtypeUnivEquiv h)

theorem split_mass (S:Finset V):mass (fun x:S=>marked x.val)+mass (fun x:{x:V//x∉S}=>marked x.val)=mass marked:=by
  let e:({x:S // marked x.val=true}⊕{x:{x:V//x∉S} // marked x.val=true})≃{x:V//marked x=true}:=
    {toFun:=Sum.elim (fun x=>⟨x.val.val,x.property⟩) (fun x=>⟨x.val.val,x.property⟩),
     invFun:=fun x=>if h:x.val∈S then .inl ⟨⟨x.val,h⟩,x.property⟩ else .inr ⟨⟨x.val,h⟩,x.property⟩
     left_inv:=by rintro (x|x) <;> simp [x.val.property]
     right_inv:=by intro x;by_cases h:x.val∈S <;> simp [h]}
  exact (Fintype.card_sum ..).symm.trans (Fintype.card_congr e)

#print axioms unknown
#print axioms split_mass
end Paper7.PermissionBridgeMarked
