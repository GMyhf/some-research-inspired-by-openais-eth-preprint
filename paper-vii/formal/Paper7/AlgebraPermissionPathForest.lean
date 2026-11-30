import Paper7.AlgebraPermissionForestRing
import Paper7.HamiltonianClock

/-! The compulsory edges of the secret tour incident to bad vertices,
interleaved with all successive edges of fixed-length fresh blocks.
These prescriptions form a genuine finite directed path forest. -/

namespace Paper7.PermissionPathForest

open Finset Equiv PermissionPureVertices CycleCompletion
open scoped Classical BigOperators

variable {L : ℕ} {B V : Type} [Fintype V] [DecidableEq V] [Fintype B]
  (z : Spanning V) (bad : Finset V) (p : B×Fin (L+1)↪V)

def tails := bad∪bad.image z.val.symm

omit [Fintype V] in
theorem near (x:V) : x∈tails z bad ↔ x∈bad ∨ z.val x∈bad := by
  rw [tails,mem_union]
  apply or_congr_right
  constructor
  · rintro h;obtain ⟨y,hy,rfl⟩ := mem_image.mp h;simpa using hy
  · intro h;exact mem_image.mpr ⟨z.val x,h,z.val.symm_apply_apply _⟩

omit [Fintype V] in
theorem protected_ (x:V) (h:x∈tails z bad) : x∈reserved z bad ∧ z.val x∈reserved z bad := by
  rcases (near z bad x).mp h with ori|nxt
  · exact ⟨mem_union_left _ (mem_union_left _ ori),mem_union_left _ (mem_union_right _ (mem_image_of_mem _ ori))⟩
  · exact ⟨mem_union_right _ (mem_image.mpr ⟨z.val x,nxt,z.val.symm_apply_apply _⟩),
      mem_union_left _ (mem_union_left _ nxt)⟩

def left : B×Fin L↪V where
  toFun t:=p (t.1,t.2.castSucc)
  inj' :=fun _ _ e=>Prod.ext (congrArg (fun q : B×Fin (L+1)=>q.1) (p.injective e))
    (Fin.castSucc_inj.mp (congrArg (fun q : B×Fin (L+1)=>q.2) (p.injective e)))

def right (t:B×Fin L) := p (t.1,t.2.succ)

noncomputable def next := Function.extend (left p) (right p) z.val

omit [Fintype V] [DecidableEq V] [Fintype B] in
theorem left_next (t:B×Fin L) : next z p (left p t)=right p t := (left p).injective.extend_apply .. 

def places := tails z bad ∪ univ.map (left p)

variable (away : ∀ t,p t∉reserved z bad)

include away in
omit [Fintype V] [Fintype B] in
theorem saved (x:V) (h:x∈tails z bad) : next z p x=z.val x := by
  rw [next,Function.extend_apply']
  rintro ⟨t,eq⟩
  exact away _ (eq.symm ▸ (protected_ z bad x h).1)

include away in
omit [Fintype V] in
theorem forest_inj : Set.InjOn (next z p) (places z bad p) := by
  intro x hx y hy same
  rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with j|j
  · rw [saved z bad p away x h,saved z bad p away y j] at same
    exact z.val.injective same
  · obtain ⟨t,_,rfl⟩ := mem_map.mp j
    rw [saved z bad p away x h,left_next] at same
    exact ((away (t.1,t.2.succ)) ((show z.val x=p (t.1,t.2.succ) from same) ▸ (protected_ z bad x h).2)).elim
  · obtain ⟨t,_,rfl⟩ := mem_map.mp h
    rw [saved z bad p away y j,left_next] at same
    exact ((away (t.1,t.2.succ)) ((show z.val y=p (t.1,t.2.succ) from same.symm) ▸ (protected_ z bad y j).2)).elim
  · obtain ⟨t,_,rfl⟩ := mem_map.mp h
    obtain ⟨w,_,rfl⟩ := mem_map.mp j
    rw [left_next,left_next] at same
    have eq := p.injective same
    have inds : t=w := Prod.ext (congrArg (fun q : B×Fin (L+1)=>q.1) eq) (Fin.succ_inj.mp (congrArg (fun q : B×Fin (L+1)=>q.2) eq))
    exact congrArg (left p) inds

noncomputable def index (origin:V) := Function.extend p (fun t=>t.2.val)
  (HamiltonianClock.position z.val origin z.property)

omit [DecidableEq V] [Fintype B] in
theorem at_port (origin:V) (t:B×Fin (L+1)) : index z p origin (p t)=t.2.val := p.injective.extend_apply .. 

include away in
omit [Fintype B] in
theorem off_port (origin x:V) (h:x∈reserved z bad) :
    index z p origin x=HamiltonianClock.position z.val origin z.property x := by
  rw [index,Function.extend_apply']
  exact fun ⟨t,eq⟩=>away t (eq.symm ▸ h)

include away in
theorem ascending (origin:V) (out:origin∉reserved z bad) (x:V) (hx:x∈places z bad p) :
    index z p origin x < index z p origin (next z p x) := by
  rcases mem_union.mp hx with h|h
  · have ⟨xmem,ymem⟩ := protected_ z bad x h
    rw [saved z bad p away x h,off_port z bad p away origin x xmem,off_port z bad p away origin _ ymem]
    have ne : z.val x≠origin := fun e=>out (e ▸ ymem)
    rw [(HamiltonianClock.position_legal z.val origin z.property).2 x ne]
    omega
  · obtain ⟨t,_,rfl⟩ := mem_map.mp h
    rw [left_next]
    change index z p origin (p (t.1,t.2.castSucc)) < index z p origin (p (t.1,t.2.succ))
    rw [at_port,at_port];exact Nat.lt_succ_self _

omit [Fintype V] in
theorem amount : (places z bad p).card≤2*bad.card+L*Fintype.card B := by
  have h := card_union_le (tails z bad) (univ.map (left p))
  have w := (card_union_le bad (bad.image z.val.symm)).trans (Nat.add_le_add_left card_image_le _)
  change (places z bad p).card ≤ (tails z bad).card + _ at h
  simp only [card_map,card_univ,Fintype.card_prod,Fintype.card_fin] at h
  rw [Nat.mul_comm (Fintype.card B) L] at h
  change (tails z bad).card ≤ bad.card+bad.card at w
  omega

include away in
omit [Fintype V] in
theorem fixed_heads (v:V) (h:v∈bad) : v∈(places z bad p).image (next z p) := by
  have keep : z.val.symm v∈tails z bad := (near z bad _).mpr (Or.inr (by simpa using h))
  exact mem_image.mpr ⟨z.val.symm v,mem_union_left _ keep,(saved z bad p away _ keep).trans (z.val.apply_symm_apply _)⟩

#print axioms forest_inj
#print axioms ascending
#print axioms amount
#print axioms fixed_heads

end Paper7.PermissionPathForest
