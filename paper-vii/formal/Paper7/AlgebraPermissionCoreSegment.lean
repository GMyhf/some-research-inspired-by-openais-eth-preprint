import Paper7.AlgebraPermissionCoreOrbit

/-! Substitute any genuine endpoint path into a proper contiguous segment
of a spanning cycle. Recover the path by closing its last vertex back to
its first. Both maps act on the actual vertex permutations. -/
namespace Paper7.PermissionCoreSegment

open Equiv Finset CycleCompletion PermissionCoreOrbit HamiltonianClock
open scoped Classical

variable {V:Type} [Fintype V] [DecidableEq V]

structure Segment (s:Spanning V) (R:Finset V) (a d:R) where
  order:Spanning R
  close:order.val d=a
  inside:∀x:R,x≠d → s.val x.val=(order.val x).val
  proper:R≠univ

variable {s:Spanning V} {R:Finset V} {a d:R} (base:Segment s R a d)

include base in
theorem leaves : s.val d.val∉R := by
  obtain ⟨x,hx,out⟩:=escape s R a base.proper
  let v:R:=⟨x,hx⟩
  by_cases same:v=d
  · simpa only [←same] using out
  · exact (out ((base.inside v same).symm ▸ (base.order.val v).property)).elim

include base in
theorem enters : s.val.symm a.val∉R := by
  intro h
  let y:R:=⟨s.val.symm a.val,h⟩
  by_cases same:y=d
  · apply leaves base
    rw [←same]
    simpa only [y,s.val.apply_symm_apply] using a.property
  · have e:=base.inside y same
    have same':base.order.val y=a:=Subtype.ext (e.symm.trans (s.val.apply_symm_apply _))
    exact same (base.order.val.injective (same'.trans base.close.symm))

include base in
theorem outside_entry (x:V) (out:x∉R) (next:s.val x∈R) : s.val x=a.val := by
  let t:R:=⟨s.val x,next⟩
  by_contra different
  have ne:base.order.val.symm t≠d:=by
    intro eq
    exact different (congrArg Subtype.val ((base.order.val.apply_symm_apply t).symm.trans ((congrArg base.order.val eq).trans base.close)))
  have h: s.val (base.order.val.symm t).val=s.val x:=(base.inside _ ne).trans (congrArg Subtype.val (base.order.val.apply_symm_apply t))
  exact out ((s.val.injective h) ▸ (base.order.val.symm t).property)

def Path (G:R→R→Prop) (a d:R) := {p:Spanning R // p.val d=a ∧ ∀x:R,x≠d → G x (p.val x)}

def internal (R:Finset V) (d:R) (x:V):Prop := x∈R ∧ x≠d.val

noncomputable def allowed (s:Spanning V) (G:R→R→Prop) (d:R) (x y:V):Prop :=
  if h:internal R d x then ∃v:R,v.val=y ∧ G ⟨x,h.1⟩ v else y=s.val x

variable (G:R→R→Prop) (p:Path G a d)

noncomputable def change_ : Perm V := Perm.viaFintypeEmbedding (align base.order p.val a) (Function.Embedding.subtype _)

theorem at_ (i:R) : change_ base G p i.val=(align base.order p.val a i).val :=
  Perm.viaFintypeEmbedding_apply_image .. 

theorem off (x:V) (notin:x∉R) : change_ base G p x=x :=
  Perm.viaFintypeEmbedding_apply_notMem_range _ _ (fun ⟨i,eq⟩=>notin (eq ▸ i.property))

theorem first_fixed : change_ base G p a.val=a.val := by rw [at_,first]
theorem final_fixed : change_ base G p d.val=d.val := by rw [at_,finish _ _ _ d base.close p.property.1]

noncomputable def insertPath : Spanning V := ⟨change_ base G p*s.val*(change_ base G p)⁻¹,
  by simpa [Set.image_univ] using s.property.conj (g:=change_ base G p)⟩

theorem inserting (x:V) :
    (insertPath base G p).val (change_ base G p x)=change_ base G p (s.val x) := by
  simp [insertPath,Perm.mul_apply]

theorem inner (i:R) (neq:i≠d) : (insertPath base G p).val i.val=(p.val.val i).val := by
  let θ:=align base.order p.val a
  let x:=θ.symm i
  have nxt:θ x=i:=θ.apply_symm_apply i
  have xd:x≠d:=by
    intro same
    apply neq
    exact nxt.symm.trans ((congrArg θ same).trans (finish _ _ _ d base.close p.property.1))
  have h:=inserting base G p x.val
  rw [at_,base.inside _ xd,at_,step] at h
  change (insertPath base G p).val (θ x).val=(p.val.val (θ x)).val at h
  rwa [nxt] at h

theorem outer (x:V) (outside:¬internal R d x) : (insertPath base G p).val x=s.val x := by
  by_cases inside:x∈R
  · have same:x=d.val:=by by_contra ne;exact outside ⟨inside,ne⟩
    subst x
    have h:=inserting base G p d.val
    rwa [final_fixed,off _ _ _ _ (leaves base)] at h
  · have h:=inserting base G p x
    rw [off _ _ _ _ inside] at h
    by_cases y:s.val x∈R
    · have eq:=outside_entry base x inside y
      rwa [eq,first_fixed,←eq] at h
    · rwa [off _ _ _ _ y] at h

theorem legal (x:V) : allowed s G d x ((insertPath base G p).val x) := by
  unfold allowed
  split
  · rename_i h
    let i:R:=⟨x,h.1⟩
    have n:i≠d:=fun e=>h.2 (congrArg Subtype.val e)
    exact ⟨p.val.val i,(inner base G p i n).symm,p.property.2 i n⟩
  · rename_i h
    exact outer base G p x h

#print axioms leaves
#print axioms enters
#print axioms legal
end Paper7.PermissionCoreSegment
