import Paper7.AlgebraPermissionPlantedCount
import Paper7.AlgebraPermissionPlantedLabels
import Paper7.AlgebraPermissionCoreSigns

/-! Encode a supplied bounded-degree instance on the fixed free physical
coordinates. Its endpoint path count is preserved exactly by planting. -/
namespace Paper7.PermissionPlantedPhysical
open Finset CycleCompletion PermissionCoreSigns PermissionSecretTour PermissionPureVertices
  PermissionRepairVertices PermissionCoreTrailer PermissionPlantedLabels PermissionPlantedOrder
  PermissionPlantedCut PermissionCorePhysical PermissionBundleFrame PermissionPhysicalSecret PermissionSecretSurvivors
open scoped Classical

variable {V X:Type} [Fintype X] [DecidableEq X] [DecidableEq V] (F:Finset (Arc V)) (J:Finset (Arc X))
  (R:Finset V) (a d:R) (f:X↪V) (s t:X)
  (placed:∀x,f x∈R ∧ f x≠a.val ∧ f x≠d.val ∧ ¬banned F a.val (f x))
  (good:∀x y,banned J x y→¬banned F (f x) (f y))
  (h:Spanning (U R a d f)) (y:U R a d f)

include good in
omit [DecidableEq X] in
theorem safe (ad:a≠d) (many:1<Fintype.card (U R a d f))
    (inside:∀j:U R a d f,¬banned F j.val (h.val j).val)
    (bridge:¬banned F (f t) (h.val y).val) (end_:¬banned F y.val d.val) :
    let e:=PermissionPlantedLabels.equiv R a d f (fun x=>(placed x).1) (fun x=>⟨(placed x).2.1,(placed x).2.2.1⟩) ad
    ∀u v,edges (banned J) s t h y u v→e u≠e v ∧ ¬banned F (e u).val (e v).val := by
  dsimp only
  let e:=PermissionPlantedLabels.equiv R a d f (fun x=>(placed x).1) (fun x=>⟨(placed x).2.1,(placed x).2.2.1⟩) ad
  letI := Fintype.one_lt_card_iff_nontrivial.mp many
  rintro (b|(x|j)) v arc
  · cases b
    · subst v;exact ⟨fun eq=>by have :=e.injective eq;contradiction,(placed s).2.2.2⟩
    · exact arc.elim
  · rcases (arc : (_ ∨ _)) with ⟨q,rfl,edge⟩|⟨rfl,rfl⟩
    · refine ⟨?_,good x q edge⟩
      intro eq
      have same:x=q:=Sum.inl.inj (Sum.inr.inj (e.injective eq))
      exact PermissionCoreEmbedding.loopless J x (same ▸ edge)
    · exact ⟨fun eq=>by have xi:=Sum.inr.inj (e.injective eq);contradiction,bridge⟩
  · change (if j=y then v=exit else v=trail (h.val j)) at arc
    split at arc
    · subst j;subst v;exact ⟨fun eq=>by have :=e.injective eq;contradiction,end_⟩
    · subst v
      refine ⟨?_,inside j⟩
      intro eq
      exact h.property.apply_ne Set.nontrivial_univ (Set.mem_univ j) (Sum.inr.inj (Sum.inr.inj (e.injective eq))).symm

variable {N K:ℕ} (S:Frame (CopyCuts.Edge N) K) (z:Spanning (Fin N))

theorem presented (large:10000≤N) (R:Finset (Fin N)) (a d:R) (ad:a≠d) (size:R.card=N/1000)
    (pure:∀v∈R,v∉avoided S z) (J:Finset (Arc X)) (s t:X)
    (degr:∀v,degree J v≤3) (n:Fintype.card X≤N/4000) :
    ∃bits:Internal S R→Bool,count (induced S R bits) a d=count (banned J) s t ∧
        ∃(f:X↪Fin N) (h:Spanning (U R a d f)) (y:U R a d f) (e:Node X (U R a d f)≃R),
          e entry=a ∧ e exit=d ∧ (∀x,(e (core x)).val=f x) ∧
          ∀i j,induced S R bits (e i) (e j)↔edges (banned J) s t h y i j := by
  let F:=prohibited S z
  obtain ⟨f,placed,good,h,y,inside,bridge,end_⟩:=planted S z large R a.val d.val a.property d.property size pure J t degr n
  let e:=PermissionPlantedLabels.equiv R a d f (fun x=>(placed x).1) (fun x=>⟨(placed x).2.1,(placed x).2.2.1⟩) ad
  let G:=edges (banned J) s t h y
  let H(u v:R):=G (e.symm u) (e.symm v)
  have many:1<Fintype.card (U R a d f):=by
    rw [Fintype.card_coe]
    have bound:=rest_size R a.val d.val f
    change 1<(rest R a.val d.val f).card
    omega
  have fits (u v:R) (yes:H u v):u≠v ∧ ¬banned F u.val v.val := by
    obtain ⟨x,rfl⟩:=e.surjective u;obtain ⟨j,rfl⟩:=e.surjective v
    have arc:G x j:=by simpa only [H,Equiv.symm_apply_apply] using yes
    exact safe F J R a d f s t placed good h y ad many inside bridge end_ x j arc
  let bits:=encode S R H
  have faithful:=encoded S z R pure H fits
  let cut_:=PermissionPlantedCount.equiv (banned J) s t h y
  let land:=PermissionPathRelabel.equiv (G:=G) (H:=induced S R bits) e entry exit (fun x j=>by
    rw [faithful];simp only [H,Equiv.symm_apply_apply])
  refine ⟨bits,(Nat.card_congr (cut_.trans land)).symm,f,h,y,e,rfl,rfl,fun _=>rfl,?_⟩
  intro i j;rw [faithful];simp only [H,Equiv.symm_apply_apply];rfl

theorem realize (large:10000≤N) (R:Finset (Fin N)) (a d:R) (ad:a≠d) (size:R.card=N/1000)
    (pure:∀v∈R,v∉avoided S z) (J:Finset (Arc X)) (s t:X)
    (degr:∀v,degree J v≤3) (n:Fintype.card X≤N/4000) :
    ∃bits:Internal S R→Bool,count (induced S R bits) a d=count (banned J) s t := by
  obtain ⟨b,answer,_⟩:=presented S z large R a d ad size pure J s t degr n
  exact ⟨b,answer⟩

#print axioms safe
#print axioms realize
end Paper7.PermissionPlantedPhysical
