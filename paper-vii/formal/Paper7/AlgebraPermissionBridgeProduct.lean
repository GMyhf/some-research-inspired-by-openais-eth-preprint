import Paper7.AlgebraPermissionBridgeOrder

/-! Cutting a directed endpoint path at the unique forward connector
and concatenating its two recovered component paths are inverse maps. -/
namespace Paper7.PermissionBridgeProduct
open Finset Equiv CycleCompletion PermissionPathRelabel PermissionBridgeOrder
open scoped Classical

variable {X Y:Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  (G:X→X→Prop) (H:Y→Y→Prop) (a u:X) (v d:Y)

abbrev Total:=Endpoints (chain G H u v) (.inl a) (.inr d)
variable (f:Total G H a u v d)

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem lstep(x:X)(ne:x≠u):∃j,f.val.val (.inl x)=.inl j ∧ G x j:=by
  have real:=f.property.2 (.inl x) (by simp)
  cases eq:f.val.val (.inl x) with
  | inl b=>rw [eq] at real;exact ⟨b,rfl,real⟩
  | inr b=>rw [eq] at real;exact (ne real.1).elim

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem rstep(y:Y)(ne:y≠d):∃j,f.val.val (.inr y)=.inr j ∧ H y j:=by
  have real:=f.property.2 (.inr y) (fun eq=>ne (Sum.inr.inj eq))
  cases eq:f.val.val (.inr y) with
  | inl b=>rw [eq] at real;exact real.elim
  | inr b=>rw [eq] at real;exact ⟨b,rfl,real⟩

omit [DecidableEq X] [DecidableEq Y] in
theorem boundary : f.val.val (.inl u)=.inr v:=by
  let T:Finset (X⊕Y):=univ.map Function.Embedding.inl
  have mem(x:X):Sum.inl x∈T:=mem_map.mpr ⟨x,mem_univ _,rfl⟩
  have out(y:Y):Sum.inr y∉T:=by rintro h;obtain ⟨_,_,eq⟩:=mem_map.mp h;contradiction
  have proper:T≠univ:=fun eq=>out d (eq ▸ mem_univ _)
  obtain ⟨z,hz,leave⟩:=PermissionCoreOrbit.escape f.val T ⟨.inl a,mem a⟩ proper
  obtain ⟨x,_,rfl⟩:=mem_map.mp hz
  have ok:=f.property.2 (.inl x) (by simp)
  change f.val.val (.inl x)∉T at leave
  cases step:f.val.val (.inl x) with
  | inl j=>exact (leave (step ▸ mem j)).elim
  | inr j=>rw [step] at ok;obtain ⟨rfl,rfl⟩:=ok;exact step

noncomputable def pullL : Endpoints G a u := PermissionBridgeRestrict.path Function.Embedding.inl G a u f.val (lstep G H a u v d f)
  ⟨.inr d,fun _=>by simp,f.property.1⟩
noncomputable def pullR : Endpoints H v d := PermissionBridgeRestrict.path Function.Embedding.inr H v d f.val (rstep G H a u v d f)
  ⟨.inl u,fun _=>by simp,boundary G H a u v d f⟩

noncomputable def equiv : Endpoints G a u × Endpoints H v d≃Total G H a u v d where
  toFun p:=join G H a u v d p.1 p.2
  invFun f:=(pullL G H a u v d f,pullR G H a u v d f)
  left_inv p:=by
    let f:=join G H a u v d p.1 p.2
    apply Prod.ext
    · apply Subtype.ext;apply Subtype.ext;apply Equiv.ext;intro x
      by_cases eq:x=u
      · subst x;exact (pullL G H a u v d f).property.1.trans p.1.property.1.symm
      · have raw:=(PermissionBridgeRestrict.real Function.Embedding.inl G a u f.val (lstep G H a u v d f) x eq).1
        exact Sum.inl.inj (raw.symm.trans (left G H a u v d p.1 p.2 x eq))
    · apply Subtype.ext;apply Subtype.ext;apply Equiv.ext;intro y
      by_cases eq:y=d
      · subst y;exact (pullR G H a u v d f).property.1.trans p.2.property.1.symm
      · have raw:=(PermissionBridgeRestrict.real Function.Embedding.inr H v d f.val (rstep G H a u v d f) y eq).1
        exact Sum.inr.inj (raw.symm.trans (right G H a u v d p.1 p.2 y eq))
  right_inv f:=by
    apply Subtype.ext;apply Subtype.ext;apply Equiv.ext
    let p:=pullL G H a u v d f;let q:=pullR G H a u v d f
    rintro (x|y)
    · by_cases eq:x=u
      · subst x;exact (PermissionBridgeOrder.boundary G H a u v d p q).1.trans (boundary G H a u v d f).symm
      · exact (left G H a u v d p q x eq).trans (PermissionBridgeRestrict.real Function.Embedding.inl G a u f.val (lstep G H a u v d f) x eq).1.symm
    · by_cases eq:y=d
      · subst y;exact (PermissionBridgeOrder.boundary G H a u v d p q).2.trans f.property.1.symm
      · exact (right G H a u v d p q y eq).trans (PermissionBridgeRestrict.real Function.Embedding.inr H v d f.val (rstep G H a u v d f) y eq).1.symm

#print axioms boundary
#print axioms equiv
end Paper7.PermissionBridgeProduct
