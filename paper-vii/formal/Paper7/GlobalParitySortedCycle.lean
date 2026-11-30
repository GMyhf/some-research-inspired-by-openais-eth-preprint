import Paper7.GlobalParityHamiltonianOrder
import Paper7.RootedWalk
import Mathlib.Data.Fintype.Sort

/-! The increasing cyclic successor of a finite injectively keyed set
is a genuine spanning permutation. Its wrap occurs only at the maximum. -/
namespace Paper7.GlobalParitySortedCycle
open Equiv
variable {V:Type*} [Fintype V] (key:V→ℕ) (inj:Function.Injective key)
    {k:ℕ} (size:Fintype.card V=k+1)
noncomputable def enumeration:Fin (k+1)≃V:=
  letI:LinearOrder V:=LinearOrder.lift' key inj
  (monoEquivOfFin V size).toEquiv
theorem monotone_ (i j:Fin (k+1)):key (enumeration key inj size i)<key (enumeration key inj size j) ↔ i<j:=by
  letI:LinearOrder V:=LinearOrder.lift' key inj
  exact (monoEquivOfFin V size).lt_iff_lt
noncomputable def next:Perm V:=(enumeration key inj size).permCongr (finRotate (k+1))
theorem next_at (i:Fin (k+1)):next key inj size (enumeration key inj size i)=enumeration key inj size (finRotate (k+1) i):=by
  rw [next,Equiv.permCongr_apply,Equiv.symm_apply_apply]
theorem relabel {α β:Type*} (e:α≃β) (g:Perm α) (live:g.IsCycleOn Set.univ):(e.permCongr g).IsCycleOn Set.univ:=by
  refine ⟨(e.permCongr g).bijective.bijOn_univ,?_⟩;intro a _ b _
  obtain ⟨i,eq⟩:=live.2 (Set.mem_univ (e.symm a)) (Set.mem_univ (e.symm b))
  refine ⟨i,?_⟩
  change (e.permCongrHom g ^ i) a=b
  rw [←map_zpow];change e ((g^i) (e.symm a))=b;rw [eq,Equiv.apply_symm_apply]
theorem spans:(next key inj size).IsCycleOn Set.univ:=relabel _ _ (RootedWalk.rotation_spans _)
def Neighbor (key:V→ℕ) (x y:V):Prop:=key x<key y ∧ ∀z,key x<key z→key y≤key z
theorem nearest (x:V) (grows:∃y,key x<key y):Neighbor key x (next key inj size x):=by
  obtain ⟨i,rfl⟩:=(enumeration key inj size).surjective x
  obtain ⟨y,lt⟩:=grows;obtain ⟨j,rfl⟩:=(enumeration key inj size).surjective y
  have h: i<j:=(monotone_ key inj size ..).mp lt
  have ip:i.val<k:=by have:=j.isLt;change i.val<j.val at h;omega
  let a:Fin k:=⟨i.val,ip⟩
  have who:i=a.castSucc:=Fin.ext rfl
  rw [who,next_at,show finRotate (k+1) a.castSucc=a.succ from finRotate_of_lt a.isLt]
  refine ⟨(monotone_ key inj size ..).mpr (Fin.castSucc_lt_succ a),?_⟩;intro z after_
  obtain ⟨u,rfl⟩:=(enumeration key inj size).surjective z
  have before:= (monotone_ key inj size ..).mp after_
  exact le_of_not_gt (fun gt=>not_lt_of_ge (show a.succ≤u from before) ((monotone_ key inj size ..).mp gt))
theorem maximum (x:V) (max_:∀y,key y≤key x):
    ∀z,key (next key inj size x)≤key z:=by
  obtain ⟨i,rfl⟩:=(enumeration key inj size).surjective x
  have eq:i=Fin.last k:=by
    apply le_antisymm (Fin.le_last i)
    exact le_of_not_gt (fun smaller=>(max_ _).not_gt ((monotone_ key inj size ..).mpr smaller))
  rw [eq,next_at,finRotate_last];intro z;obtain ⟨j,rfl⟩:=(enumeration key inj size).surjective z
  exact le_of_not_gt (fun bad=>(Fin.not_lt_zero _) ((monotone_ key inj size ..).mp bad))
theorem unique (f:Perm V) (go:∀x,(∃y,key x<key y)→key x<key (f x)):next key inj size=f:=by
  apply GlobalParityHamiltonianOrder.dominates _ _ key inj;intro x
  by_cases grows:∃y,key x<key y
  · exact (nearest key inj size x grows).2 _ (go x grows)
  · push_neg at grows;exact maximum key inj size x grows _
#print axioms spans
#print axioms nearest
#print axioms unique
end Paper7.GlobalParitySortedCycle

