import Paper7.DNNFOriginalIndexedTables
import Paper7.DNNFOriginalFile
import Paper7.DNNFOriginalWork

/-! An ordered normalizer and an indexed, parseable projection starting
with the original clauses. The input coordinate order is explicit. -/
namespace Paper7.DNNF.OrdinaryTree
open Finset
variable {V W : Type} [DecidableEq V] [DecidableEq W] {m : ℕ}

structure Plan (V : Type) where
  tree : Binary V
  membershipTests : ℕ

namespace Tree

def build (e : V ≃ Fin m) : Tree V → Plan V
  | .single b => ⟨.leaf b,0⟩
  | .attach p q =>
    let left := build e p
    let right := build e q
    let extra := right.tree.bag \ p.bag
    let names := Coordinates.listing e extra
    let bridge := Binary.pass p.bag (Binary.drops names.values right.tree)
    ⟨.join p.bag left.tree bridge,left.membershipTests+right.membershipTests+names.membershipTests⟩

def finish (e : V ≃ Fin m) (t : Tree V) : Plan V :=
  let plan := build e t
  let names := Coordinates.listing e (plan.tree.bag \ ∅)
  ⟨.pass ∅ (Binary.drops names.values plan.tree),plan.membershipTests+names.membershipTests⟩

theorem build_bag (e : V ≃ Fin m) (t : Tree V) : (build e t).tree.bag = t.bag := by
  cases t <;> rfl

theorem build_tests (e : V ≃ Fin m) (t : Tree V) :
    (build e t).membershipTests + m = t.size*m := by
  induction t with
  | single => simp [build,size]
  | attach p q hp hq =>
    simp only [build,Coordinates.list_tests,size,Nat.add_mul]
    omega

theorem finish_tests (e : V ≃ Fin m) (t : Tree V) : (finish e t).membershipTests = t.size*m := by
  simp only [finish,Coordinates.list_tests,build_tests]

theorem build_holds (e : V ≃ Fin m) (t : Tree V) (z : V → Bool) :
    (build e t).tree.holds z ↔ t.holds z := by
  induction t with
  | single => rfl
  | attach p q hp hq =>
    exact and_congr hp (((Binary.ordered_bridge e p.bag _).2.2.2 z).trans hq)

theorem build_owned (e : V ≃ Fin m) (t : Tree V) (conn : t.connected) :
    (build e t).tree.owned = t.scope \ t.bag := by
  induction t with
  | single b => simp [build,Binary.owned,scope,bag]
  | attach p q hp hq =>
    obtain ⟨cp,cq,ends⟩ := (connected_iff p q).mp conn
    change (build e p).tree.owned ∪ (Binary.orderedBridge e p.bag (build e q).tree).owned =
      (p.scope ∪ q.scope) \ p.bag
    rw [hp cp,(Binary.ordered_bridge _ _ _).2.1,hq cq,build_bag]
    ext i
    have ps : i ∈ p.bag → i ∈ p.scope := fun h => bag_subset p h
    have qs : i ∈ q.bag → i ∈ q.scope := fun h => bag_subset q h
    have shared : i ∈ p.scope → i ∈ q.scope → i ∈ p.bag ∧ i ∈ q.bag :=
      fun l r => mem_inter.mp (ends (mem_inter.mpr ⟨l,r⟩))
    simp only [mem_union,mem_sdiff]
    tauto

theorem build_valid (e : V ≃ Fin m) (t : Tree V) (conn : t.connected) :
    (build e t).tree.valid := by
  induction t with
  | single => trivial
  | attach p q hp hq =>
    obtain ⟨cp,cq,ends⟩ := (connected_iff p q).mp conn
    have sep : Disjoint (build e q).tree.owned (build e q).tree.bag := by
      rw [build_owned e q cq,build_bag]
      exact sdiff_disjoint
    refine ⟨hp cp,Binary.ordered_bridge_valid _ _ _ (hq cq) sep,(build_bag e p).le,
      (Binary.ordered_bridge e p.bag _).1.le,?_⟩
    change Disjoint (build e p).tree.owned (Binary.orderedBridge e p.bag _).owned
    rw [build_owned e p cp,(Binary.ordered_bridge _ _ _).2.1,build_owned e q cq,build_bag]
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨hin,out⟩ := mem_sdiff.mp hi
    have side : i ∈ q.scope := (mem_union.mp hj).elim (fun h => (mem_sdiff.mp h).1)
      (fun h => bag_subset q (mem_sdiff.mp h).1)
    exact out (mem_inter.mp (ends (mem_inter.mpr ⟨hin,side⟩))).1

theorem build_size (e : V ≃ Fin m) (t : Tree V) (w : ℕ) (hw : t.bounded w) :
    (build e t).tree.bounded w ∧ (build e t).tree.size+(w+2) ≤ t.size*(w+3) := by
  induction t with
  | single b => exact ⟨⟨hw,trivial⟩,by simp [build,Binary.size,size];omega⟩
  | attach p q hp hq =>
    obtain ⟨pb,ps⟩ := hp hw.1
    obtain ⟨qb,qs⟩ := hq hw.2
    have parent := p.width_root w hw.1
    refine ⟨⟨parent,pb,Binary.ordered_bridge_bounded e _ _ w parent qb⟩,?_⟩
    have sc : ((build e q).tree.bag \ p.bag).card ≤ w :=
      (card_le_card sdiff_subset).trans (Binary.bounded_root _ _ qb)
    change (build e p).tree.size+(Binary.orderedBridge e p.bag (build e q).tree).size+1+_ ≤
      (p.size+q.size)*(w+3)
    rw [(Binary.ordered_bridge _ _ _).2.2.1,Nat.add_mul]
    omega

theorem finish_spec (e : V ≃ Fin m) (t : Tree V) (w : ℕ) (conn : t.connected)
    (hw : t.bounded w) :
    (finish e t).tree.bag = ∅ ∧ (finish e t).tree.valid ∧
    (finish e t).tree.bounded w ∧ (finish e t).tree.size ≤ t.size*(w+3) ∧
    ∀ z, (finish e t).tree.holds z ↔ t.holds z := by
  obtain ⟨bw,cost⟩ := build_size e t w hw
  have sep : Disjoint (build e t).tree.owned (build e t).tree.bag := by
    rw [build_owned e t conn,build_bag]
    exact sdiff_disjoint
  have shape := Binary.ordered_bridge e (∅ : Finset V) (build e t).tree
  refine ⟨shape.1,Binary.ordered_bridge_valid e _ _ (build_valid e t conn) sep,
    Binary.ordered_bridge_bounded e _ _ w (by simp) bw,?_,fun z =>
      (shape.2.2.2 z).trans (build_holds e t z)⟩
  change (Binary.orderedBridge e ∅ (build e t).tree).size ≤ _
  rw [shape.2.2.1,sdiff_empty]
  have h := Binary.bounded_root _ _ bw
  omega

def full (e : V ≃ Fin m) (t : Tree V) (w : ℕ) (conn : t.connected) (hw : t.bounded w) :=
  let B := (finish e t).tree
  let T := Binary.orderedRecords e B
  let bound := B.ordered_bounded e w (finish_spec e t w conn hw).2.2.1
  (T.table bound).dag

theorem full_spec (e : V ≃ Fin m) (t : Tree V) (w : ℕ) (conn : t.connected) (hw : t.bounded w) :
    let D := full e t w conn hw
    D.Decomp ∧ D.Deterministic ∧ ∀ z, D.sem z D.root ↔ t.holds z := by
  obtain ⟨empty,ok,bw,_,truth⟩ := finish_spec e t w conn hw
  let B := (finish e t).tree
  let T := Binary.orderedRecords e B
  let bound := B.ordered_bounded e w bw
  have v := B.ordered_valid e ok
  have zero : T.bag T.root = ∅ := by
    change (B.nodeAt (B.number B.top)).bag = ∅
    rw [Binary.nodeAt_root]
    exact empty
  refine ⟨T.table_decomp bound v,T.table_deterministic bound,?_⟩
  intro z
  apply (T.compile_root bound v zero z).trans
  change (Binary.orderedRecords e B).actual z (B.number B.top) ↔ t.holds z
  rw [Binary.ordered_actual,Binary.nodeAt_root]
  exact truth z

end Tree
end Paper7.DNNF.OrdinaryTree

#print axioms Paper7.DNNF.OrdinaryTree.Tree.finish_tests
#print axioms Paper7.DNNF.OrdinaryTree.Tree.finish_spec
#print axioms Paper7.DNNF.OrdinaryTree.Tree.full_spec
