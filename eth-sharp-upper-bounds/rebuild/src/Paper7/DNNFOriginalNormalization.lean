import Paper7.DNNFOriginalBridges

/-! Normalize an unbounded-branch ordinary tree by folding child joins
at the unchanged parent bag. Only genuine differences are forgotten. -/
noncomputable section
namespace Paper7.DNNF.OrdinaryTree.Tree
open Finset
open scoped Classical
variable {V:Type} [DecidableEq V]

def normalize : Tree V→Binary V
  | .single b=>.leaf b
  | .attach p t=>.join p.bag p.normalize (Binary.bridge p.bag t.normalize)

def closed (t:Tree V) := Binary.bridge ∅ t.normalize

theorem bag_subset (t:Tree V) : t.bag⊆t.scope := by
  intro v h;exact (scope_iff t v).mpr ⟨t.root,root_bag t ▸ h⟩

theorem normalize_bag (t:Tree V) : t.normalize.bag=t.bag := by cases t <;> rfl

theorem normalize_holds (t:Tree V) (z:V→Bool) : t.normalize.holds z ↔ t.holds z := by
  induction t with
  | single=>rfl
  | attach p t hp ht=>
    exact and_congr hp (((Binary.bridge_shape p.bag t.normalize).2.2.2 z).trans ht)

theorem normalize_owned (t:Tree V) (ok:t.connected) : t.normalize.owned=t.scope\t.bag := by
  induction t with
  | single b=>simp [normalize,Binary.owned,scope,bag]
  | attach p t hp ht=>
    obtain ⟨cp,ct,ends⟩:=(connected_iff p t).mp ok
    change p.normalize.owned∪(Binary.bridge p.bag t.normalize).owned= (p.scope∪t.scope)\p.bag
    rw [hp cp,(Binary.bridge_shape _ _).2.1,ht ct,normalize_bag]
    ext i
    have psub:i∈p.bag→i∈p.scope:=fun h=>bag_subset p h
    have tsub:i∈t.bag→i∈t.scope:=fun h=>bag_subset t h
    have shared:i∈p.scope→i∈t.scope→i∈p.bag∧i∈t.bag:=fun l r=>mem_inter.mp (ends (mem_inter.mpr ⟨l,r⟩))
    simp only [mem_union,mem_sdiff];tauto

theorem normalize_valid (t:Tree V) (ok:t.connected) : t.normalize.valid := by
  induction t with
  | single=>trivial
  | attach p t hp ht=>
    obtain ⟨cp,ct,ends⟩:=(connected_iff p t).mp ok
    have sep:Disjoint t.normalize.owned t.normalize.bag:=by rw [normalize_owned t ct,normalize_bag];exact sdiff_disjoint
    refine ⟨hp cp,Binary.bridge_valid _ _ (ht ct) sep,(normalize_bag p).le,(Binary.bridge_shape _ _).1.le,?_⟩
    rw [normalize_owned p cp,(Binary.bridge_shape _ _).2.1,normalize_owned t ct,normalize_bag]
    apply disjoint_left.mpr;intro i hi hj
    obtain ⟨hit,skip⟩:=mem_sdiff.mp hi
    have other:i∈t.scope:=(mem_union.mp hj).elim (fun h=>(mem_sdiff.mp h).1) (fun h=>bag_subset t (mem_sdiff.mp h).1)
    exact skip (mem_inter.mp (ends (mem_inter.mpr ⟨hit,other⟩))).1

theorem normalize_cost (t:Tree V) (w:ℕ) (hw:t.bounded w) :
    t.normalize.bounded w ∧ t.normalize.size+(w+2)≤t.size*(w+3) := by
  induction t with
  | single b=>exact ⟨⟨hw,trivial⟩,by simp [normalize,Binary.size,size];omega⟩
  | attach p t hp ht=>
    obtain ⟨pb,ps⟩:=hp hw.1
    obtain ⟨tb,ts⟩:=ht hw.2
    have parent:=p.width_root w hw.1
    refine ⟨⟨parent,pb,Binary.bridge_bounded _ _ w parent tb⟩,?_⟩
    have children: (t.normalize.bag\p.bag).card≤w:=(card_le_card sdiff_subset).trans (Binary.bounded_root _ _ tb)
    change p.normalize.size+(Binary.bridge p.bag t.normalize).size+1+_≤(p.size+t.size)*(w+3)
    rw [(Binary.bridge_shape _ _).2.2.1,Nat.add_mul];omega

theorem root_tree (t:Tree V) (w:ℕ) (ok:t.connected) (hw:t.bounded w) :
    t.closed.bag=∅ ∧ t.closed.valid ∧ t.closed.bounded w ∧ t.closed.size≤t.size*(w+3) ∧
    ∀z,t.closed.holds z↔t.holds z := by
  have shape:=Binary.bridge_shape (∅:Finset V) t.normalize
  obtain ⟨bounded,cost⟩:=normalize_cost t w hw
  have sep:Disjoint t.normalize.owned t.normalize.bag:=by rw [normalize_owned t ok,normalize_bag];exact sdiff_disjoint
  refine ⟨shape.1,Binary.bridge_valid _ _ (normalize_valid t ok) sep,Binary.bridge_bounded _ _ _ (by simp) bounded,?_,fun z=>(shape.2.2.2 z).trans (normalize_holds t z)⟩
  rw [closed,shape.2.2.1,sdiff_empty]
  have sm:=Binary.bounded_root _ _ bounded;omega

end Paper7.DNNF.OrdinaryTree.Tree
#print axioms Paper7.DNNF.OrdinaryTree.Tree.root_tree
