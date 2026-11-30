import Paper7.DNNFOriginalBridgePlan

/-! Source recursion for physical normalized records. Every public bag
receives its coordinate/table circuit. All other bags, tags and addresses
are built by the compiler, including the empty root. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder
open OrdinaryFile.Writer BitStream WordSimulation BitRows OrdinarySource
variable {I V α : Type} [DecidableEq V] {m a w : ℕ}

structure SiteData (I : Type) (a w : ℕ) where
  coords : Block I (Bank a w)
  allowed : Block I (Fin (2^w))

def topSite : (s : Shape α)→Site s
  | .bag _ => () | .attach p _ => .inl (topSite p)

def treeOf : (s : Shape α)→(Site s→Bag V)→Tree V
  | .bag _,labels => .single (labels ())
  | .attach p q,labels => .attach (treeOf p (fun i => labels (.inl i))) (treeOf q (fun i => labels (.inr i)))

omit [DecidableEq V] in
theorem treeOf_root (s : Shape α) (labels : Site s→Bag V) :
    (treeOf s labels).bag=(labels (topSite s)).vars := by
  induction s with
  | bag => rfl
  | attach p _ hp _ => exact hp _

omit [DecidableEq V] in
theorem treeOf_size (s : Shape α) (labels : Site s→Bag V) : (treeOf s labels).size=leaves s := by
  induction s with
  | bag => rfl
  | attach p q hp hq => exact congrArg₂ Nat.add (hp _) (hq _)

def fromSites : (s : Shape α) → (Site s→SiteData I a w) → RecordPlan I a w
  | .bag _,data => .leaf (basicRecord .leaf (data ()).coords (data ()).allowed)
  | .attach p q,data =>
    let L := fun i => data (.inl i)
    let R := fun i => data (.inr i)
    let parent := (L (topSite p)).coords
    .two (fromSites p L) (bridgePlan (R (topSite q)).coords parent (fromSites q R))
      (basicRecord .join parent (allRows I w))

def emptyBank (a w : ℕ) : Block I (Bank a w) := (Block.constant false).project (fun _ => ())

def originalPlan (s : Shape α) (data : Site s→SiteData I a w) :=
  bridgePlan (data (topSite s)).coords (emptyBank a w) (fromSites s data)

theorem fromSites_realize (e : V ≃ Fin m) (v : I→Bool) (s : Shape α) (data : Site s→SiteData I (addressWidth m) w)
    (labels : Site s→Bag V) (hw : (treeOf s labels).bounded w)
    (keys : ∀ i,(data i).coords.run v=bankPins e (Coordinates.listing e (labels i).vars).values)
    (rows : ∀ i r,(data i).allowed.run v r=decide (rowAssignment e (labels i).vars r∈(labels i).rows)) :
    Represents e v (fromSites s data) (paddedTree e w (treeOf s labels)) := by
  induction s with
  | bag raw => exact represents_leaf e v _ _ (leaf_value e v _ _ _ (keys ()) (rows ()))
  | attach p q hp hq =>
    let L := fun i => labels (.inl i)
    let R := fun i => labels (.inr i)
    let left := treeOf p L
    let right := treeOf q R
    have parent : (data (.inl (topSite p))).coords.run v = bankPins e (Coordinates.listing e left.bag).values := by rw [treeOf_root]; exact keys _
    have child : (data (.inr (topSite q))).coords.run v = bankPins e (Coordinates.listing e (paddedTree e w right).bag).values := by
      rw [tree_bag,treeOf_root]
      exact keys _
    have small : (paddedTree e w right).bag.card≤w := by rw [tree_bag]; exact right.width_root w hw.2
    have lOk := hp (fun i => data (.inl i)) L hw.1 (fun i => keys (.inl i)) (fun i => rows (.inl i))
    have rOk := hq (fun i => data (.inr i)) R hw.2 (fun i => keys (.inr i)) (fun i => rows (.inr i))
    have bridge := bridge_realize e v _ left.bag _ rOk _ _ child parent small (left.width_root w hw.1)
    exact lOk.join bridge _ _ (join_value e v left.bag _ _ _ parent)

theorem empty_bank (e : V ≃ Fin m) (v : I→Bool) :
    (emptyBank (addressWidth m) w).run v = bankPins e (Coordinates.listing e ∅).values := by
  have len := Coordinates.list_length e ∅
  have E : (Coordinates.listing e ∅).values = [] := List.length_eq_zero_iff.mp (by simpa using len)
  funext ⟨i,p⟩
  cases p <;> simp [emptyBank,Block.run,bankPins,E,pins,wordValue]

theorem original_realize (e : V ≃ Fin m) (v : I→Bool) (s : Shape α) (data : Site s→SiteData I (addressWidth m) w)
    (labels : Site s→Bag V) (hw : (treeOf s labels).bounded w)
    (keys : ∀ i,(data i).coords.run v=bankPins e (Coordinates.listing e (labels i).vars).values)
    (rows : ∀ i r,(data i).allowed.run v r=decide (rowAssignment e (labels i).vars r∈(labels i).rows)) :
    Represents e v (originalPlan s data) (closedTree e w (treeOf s labels)) := by
  have parent : (data (topSite s)).coords.run v=bankPins e (Coordinates.listing e (paddedTree e w (treeOf s labels)).bag).values := by
    rw [tree_bag,treeOf_root]
    exact keys (topSite s)
  have small : (paddedTree e w (treeOf s labels)).bag.card≤w := by rw [tree_bag]; exact (treeOf s labels).width_root w hw
  exact bridge_realize e v _ ∅ _ (fromSites_realize e v s data labels hw keys rows) _ _ parent (empty_bank e v) small (by simp)

def planPrice (a w C R : ℕ) := 2*(C+1)+R+diffPrice a w+(w+1)*(1+diffPrice a w)+5

theorem fromSites_cost (s : Shape α) (data : Site s→SiteData I a w) (C R : ℕ)
    (hc : ∀ i,(data i).coords.gates≤C) (hr : ∀ i,(data i).allowed.gates≤R) :
    (fromSites s data).maxCost≤planPrice a w C R := by
  induction s with
  | bag raw =>
    change (basicRecord _ _ _).gates≤_
    rw [basic_cost]
    have := hc ()
    have := hr ()
    unfold planPrice
    omega
  | attach p q hp hq =>
    have L := hp (fun i => data (.inl i)) (fun i => hc (.inl i)) (fun i => hr (.inl i))
    have Q := hq (fun i => data (.inr i)) (fun i => hc (.inr i)) (fun i => hr (.inr i))
    have cp := hc (.inl (topSite p))
    have cq := hc (.inr (topSite q))
    apply max_le (max_le L (bridge_cost _ _ _ _ Q (by dsimp only; unfold planPrice; omega)))
    rw [basic_cost]
    change (data (.inl (topSite p))).coords.gates+1+2≤_
    unfold planPrice
    omega

theorem original_cost (s : Shape α) (data : Site s→SiteData I a w) (C R : ℕ)
    (hc : ∀ i,(data i).coords.gates≤C) (hr : ∀ i,(data i).allowed.gates≤R) :
    (originalPlan s data).compile.gates ≤ (originalPlan s data).layout.count*planPrice a w C R+2 := by
  apply (RecordPlan.compile_cost _).trans
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  apply bridge_cost _ _ _ _ (fromSites_cost s data C R hc hr)
  have := hc (topSite s)
  change _+1+_+3≤_
  unfold planPrice
  omega

end Paper7.DNNF.OrdinaryTree.SparseOrder
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.original_realize
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.original_cost
