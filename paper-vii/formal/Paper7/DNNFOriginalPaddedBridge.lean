import Paper7.DNNFOriginalSparseTables

/-! A fixed-length realization of the existing ordinary forget bridge.
After the genuine forget records it spends the remaining width slots on
identity passes. This gives addressable topology determined entirely by
the source tree syntax and width. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder
open Finset
variable {V : Type} [DecidableEq V] {m : ℕ}

def waitPass : ℕ→Binary V→Binary V
  | 0,t => t
  | n+1,t => .pass t.bag (waitPass n t)

theorem wait_bag (n : ℕ) (t : Binary V) : (waitPass n t).bag=t.bag := by cases n <;> rfl

theorem wait_owned (n : ℕ) (t : Binary V) : (waitPass n t).owned=t.owned := by induction n <;> simp_all [waitPass,Binary.owned]

theorem wait_truth (n : ℕ) (t : Binary V) (z : V→Bool) : (waitPass n t).holds z ↔ t.holds z := by
  induction n <;> simp_all [waitPass,Binary.holds]

theorem wait_size (n : ℕ) (t : Binary V) : (waitPass n t).size=t.size+n := by
  induction n <;> simp_all [waitPass,Binary.size,Nat.add_assoc]

theorem wait_valid (n : ℕ) (t : Binary V) (ok : t.valid) : (waitPass n t).valid := by
  induction n with
  | zero => exact ok
  | succ n ih => exact ⟨ih,(wait_bag n t).le⟩

theorem wait_bounded (n : ℕ) (t : Binary V) (w : ℕ) (ok : t.bounded w) : (waitPass n t).bounded w := by
  induction n with
  | zero => exact ok
  | succ n ih => exact ⟨Binary.bounded_root t w ok,ih⟩

def paddedBridge (e : V ≃ Fin m) (w : ℕ) (target : Finset V) (t : Binary V) :=
  let r := Coordinates.listing e (t.bag \ target)
  Binary.pass target (waitPass (w-r.values.length) (Binary.drops r.values t))

theorem padded_shape (e : V ≃ Fin m) (w : ℕ) (target : Finset V) (t : Binary V) :
    (paddedBridge e w target t).bag=target ∧
    (paddedBridge e w target t).owned=t.owned ∪ (t.bag \ target) ∧
    (∀ z,(paddedBridge e w target t).holds z ↔ t.holds z) := by
  let xs := (Coordinates.listing e (t.bag \ target)).values
  obtain ⟨_,own,_,truth⟩ := Binary.drops_shape xs t
  refine ⟨rfl,?_,?_⟩
  · change (waitPass (w-xs.length) (Binary.drops xs t)).owned=_
    rw [wait_owned,own,Coordinates.list_finset]
  · intro z
    exact (wait_truth _ _ z).trans (truth z)

theorem padded_valid (e : V ≃ Fin m) (w : ℕ) (target : Finset V) (t : Binary V) (ok : t.valid)
    (sep : Disjoint t.owned t.bag) : (paddedBridge e w target t).valid := by
  obtain ⟨inner,sub⟩ := Binary.ordered_bridge_valid e target t ok sep
  exact ⟨wait_valid _ _ inner,(wait_bag ..).le.trans sub⟩

theorem padded_bound (e : V ≃ Fin m) (w : ℕ) (target : Finset V) (t : Binary V)
    (hb : target.card≤w) (ok : t.bounded w) : (paddedBridge e w target t).bounded w :=
  ⟨hb,wait_bounded _ _ _ (Binary.drops_bounded _ _ w ok)⟩

theorem padded_size (e : V ≃ Fin m) (w : ℕ) (target : Finset V) (t : Binary V) (ok : t.bag.card≤w) :
    (paddedBridge e w target t).size=t.size+w+1 := by
  let xs := (Coordinates.listing e (t.bag \ target)).values
  have fit : xs.length≤w := (Coordinates.list_length e _).le.trans ((card_le_card sdiff_subset).trans ok)
  change (waitPass _ (Binary.drops xs t)).size+1=_
  rw [wait_size,(Binary.drops_shape xs t).2.2.1]
  change t.size+xs.length+(w-xs.length)+1=t.size+w+1
  omega

def paddedTree (e : V ≃ Fin m) (w : ℕ) : Tree V→Binary V
  | .single b => .leaf b
  | .attach p q => .join p.bag (paddedTree e w p) (paddedBridge e w p.bag (paddedTree e w q))

def closedTree (e : V ≃ Fin m) (w : ℕ) (t : Tree V) := paddedBridge e w ∅ (paddedTree e w t)

theorem tree_bag (e : V ≃ Fin m) (w : ℕ) (t : Tree V) : (paddedTree e w t).bag=t.bag := by cases t <;> rfl

theorem tree_truth (e : V ≃ Fin m) (w : ℕ) (t : Tree V) (z : V→Bool) :
    (paddedTree e w t).holds z ↔ t.holds z := by
  induction t with
  | single => rfl
  | attach p q hp hq => exact and_congr hp (((padded_shape e w p.bag _).2.2 z).trans hq)

theorem tree_owned (e : V ≃ Fin m) (w : ℕ) (t : Tree V) (ok : t.connected) :
    (paddedTree e w t).owned = t.scope \ t.bag := by
  induction t with
  | single b => simp [paddedTree,Binary.owned,Tree.scope,Tree.bag]
  | attach p q hp hq =>
    obtain ⟨cp,cq,edge⟩ := (Tree.connected_iff p q).mp ok
    change (paddedTree e w p).owned ∪ (paddedBridge e w p.bag (paddedTree e w q)).owned=_
    rw [hp cp,(padded_shape ..).2.1,hq cq,tree_bag]
    change _ = (p.scope ∪ q.scope) \ p.bag
    ext x
    have psub : x∈p.bag → x∈p.scope := fun h => p.bag_subset h
    have qsub : x∈q.bag → x∈q.scope := fun h => q.bag_subset h
    have both : x∈p.scope → x∈q.scope → x∈p.bag ∧ x∈q.bag := fun l r => mem_inter.mp (edge (mem_inter.mpr ⟨l,r⟩))
    simp only [mem_union,mem_sdiff]
    tauto

theorem tree_valid (e : V ≃ Fin m) (w : ℕ) (t : Tree V) (ok : t.connected) : (paddedTree e w t).valid := by
  induction t with
  | single => trivial
  | attach p q hp hq =>
    obtain ⟨cp,cq,edge⟩ := (Tree.connected_iff p q).mp ok
    have sep : Disjoint (paddedTree e w q).owned (paddedTree e w q).bag := by rw [tree_owned _ _ _ cq,tree_bag]; exact sdiff_disjoint
    refine ⟨hp cp,padded_valid e w _ _ (hq cq) sep,(tree_bag ..).le,(padded_shape ..).1.le,?_⟩
    rw [tree_owned _ _ _ cp,(padded_shape ..).2.1,tree_owned _ _ _ cq,tree_bag]
    apply disjoint_left.mpr
    intro x inP inQ
    obtain ⟨hx,skip⟩ := mem_sdiff.mp inP
    have qx : x∈q.scope := (mem_union.mp inQ).elim (fun h => (mem_sdiff.mp h).1) (fun h => q.bag_subset (mem_sdiff.mp h).1)
    exact skip (mem_inter.mp (edge (mem_inter.mpr ⟨hx,qx⟩))).1

theorem tree_size (e : V ≃ Fin m) (w : ℕ) (t : Tree V) (hw : t.bounded w) :
    (paddedTree e w t).bounded w ∧ (paddedTree e w t).size + (w+2) = t.size*(w+3) := by
  induction t with
  | single b => exact ⟨⟨hw,trivial⟩,by simp [paddedTree,Binary.size,Tree.size]; omega⟩
  | attach p q hp hq =>
    obtain ⟨pb,ps⟩ := hp hw.1
    obtain ⟨qb,qs⟩ := hq hw.2
    have root := p.width_root w hw.1
    refine ⟨⟨root,pb,padded_bound _ _ _ _ root qb⟩,?_⟩
    change (paddedTree e w p).size + (paddedBridge e w p.bag (paddedTree e w q)).size + 1 + _ = (p.size + q.size)*(w+3)
    rw [padded_size _ _ _ _ (Binary.bounded_root _ _ qb),Nat.add_mul]
    omega

theorem closed_spec (e : V ≃ Fin m) (w : ℕ) (t : Tree V) (conn : t.connected) (hw : t.bounded w) :
    (closedTree e w t).bag=∅ ∧ (closedTree e w t).valid ∧ (closedTree e w t).bounded w ∧
    (closedTree e w t).size+1=t.size*(w+3) ∧ ∀ z,(closedTree e w t).holds z ↔ t.holds z := by
  obtain ⟨bound,size⟩ := tree_size e w t hw
  have sep : Disjoint (paddedTree e w t).owned (paddedTree e w t).bag := by rw [tree_owned _ _ _ conn,tree_bag]; exact sdiff_disjoint
  refine ⟨rfl,padded_valid e w _ _ (tree_valid _ _ _ conn) sep,padded_bound _ _ _ _ (by simp) bound,?_,?_⟩
  · rw [closedTree,padded_size _ _ _ _ (Binary.bounded_root _ _ bound)]
    omega
  · intro z
    exact ((padded_shape e w ∅ _).2.2 z).trans (tree_truth e w t z)

end Paper7.DNNF.OrdinaryTree.SparseOrder
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.closed_spec
