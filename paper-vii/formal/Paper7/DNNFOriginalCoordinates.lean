import Paper7.DNNFOriginalIndex
import Mathlib.Data.List.NodupEquivFin

/-! The order of the declared input coordinates supplies each bag enumeration.
The list used to forget coordinates and the inverse address calculation both
come from a finite scan. -/
namespace Paper7.DNNF.OrdinaryTree.Coordinates

variable {V : Type} [DecidableEq V] {m : ℕ}

structure Listing (V : Type) where
  values : List V
  membershipTests : ℕ

def filter (s : Finset V) : List V → Listing V
  | [] => ⟨[],0⟩
  | v::vs =>
    let rest := filter s vs
    if v ∈ s then ⟨v::rest.values,rest.membershipTests+1⟩
    else ⟨rest.values,rest.membershipTests+1⟩

theorem filter_spec (s : Finset V) (xs : List V) :
    (filter s xs).values = xs.filter (fun v => decide (v ∈ s)) ∧
      (filter s xs).membershipTests = xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    by_cases h : x ∈ s <;> simp [filter,h,ih.1,ih.2]

def listing (e : V ≃ Fin m) (s : Finset V) := filter s (List.ofFn e.symm)

theorem list_tests (e : V ≃ Fin m) (s : Finset V) : (listing e s).membershipTests = m := by
  simp only [listing,(filter_spec _ _).2,List.length_ofFn]

theorem list_mem (e : V ≃ Fin m) (s : Finset V) (u : V) :
    u ∈ (listing e s).values ↔ u ∈ s := by
  rw [listing,(filter_spec _ _).1,List.mem_filter]
  have mem : u ∈ List.ofFn e.symm := List.mem_ofFn.mpr ⟨e u,e.symm_apply_apply u⟩
  simp [mem]

theorem list_nodup (e : V ≃ Fin m) (s : Finset V) : (listing e s).values.Nodup := by
  rw [listing,(filter_spec _ _).1]
  exact (List.nodup_ofFn.mpr e.symm.injective).filter _

theorem list_finset (e : V ≃ Fin m) (s : Finset V) : (listing e s).values.toFinset = s := by
  ext v
  simp only [List.mem_toFinset,list_mem]

theorem list_length (e : V ≃ Fin m) (s : Finset V) : (listing e s).values.length = s.card := by
  rw [← List.toFinset_card_of_nodup (list_nodup e s),list_finset]

def enumerate (e : V ≃ Fin m) (s : Finset V) : Fin s.card ≃ s :=
  ((finCongr (list_length e s).symm).trans
    (List.Nodup.getEquiv (listing e s).values (list_nodup e s))).trans
      (Equiv.subtypeEquivRight (list_mem e s))

theorem coordinate (e : V ≃ Fin m) (s : Finset V) (v : s) :
    ((enumerate e s).symm v).val = (listing e s).values.idxOf v.val := rfl

end Paper7.DNNF.OrdinaryTree.Coordinates

namespace Paper7.DNNF.OrdinaryTree.Binary
open Finset Coordinates
variable {V : Type} [DecidableEq V] {m : ℕ}

def orderedBridge (e : V ≃ Fin m) (target : Finset V) (t : Binary V) :=
  pass target (drops (listing e (t.bag \ target)).values t)

theorem ordered_bridge (e : V ≃ Fin m) (b : Finset V) (t : Binary V) :
    (orderedBridge e b t).bag = b ∧
    (orderedBridge e b t).owned = t.owned ∪ (t.bag \ b) ∧
    (orderedBridge e b t).size = t.size + (t.bag \ b).card + 1 ∧
    ∀ z, (orderedBridge e b t).holds z ↔ t.holds z := by
  obtain ⟨_,os,sz,truth⟩ := drops_shape (listing e (t.bag \ b)).values t
  exact ⟨rfl,by simpa [orderedBridge,owned,list_finset] using os,
    by simp [orderedBridge,size,sz,list_length],truth⟩

theorem ordered_bridge_valid (e : V ≃ Fin m) (b : Finset V) (t : Binary V)
    (ok : t.valid) (sep : Disjoint t.owned t.bag) : (orderedBridge e b t).valid := by
  refine ⟨drops_valid _ _ ok (list_nodup _ _) ?_ ?_,?_⟩
  · rw [list_finset]
    exact sdiff_subset
  · rw [list_finset]
    exact disjoint_of_subset_right sdiff_subset sep
  · rw [(drops_shape _ _).1,list_finset]
    intro i hi
    obtain ⟨mem,out⟩ := mem_sdiff.mp hi
    by_contra no
    exact out (mem_sdiff.mpr ⟨mem,no⟩)

theorem ordered_bridge_bounded (e : V ≃ Fin m) (b : Finset V) (t : Binary V)
    (w : ℕ) (hb : b.card ≤ w) (hw : t.bounded w) :
    (orderedBridge e b t).bounded w := ⟨hb,drops_bounded _ _ w hw⟩

end Paper7.DNNF.OrdinaryTree.Binary

#print axioms Paper7.DNNF.OrdinaryTree.Coordinates.list_tests
#print axioms Paper7.DNNF.OrdinaryTree.Coordinates.coordinate
#print axioms Paper7.DNNF.OrdinaryTree.Binary.ordered_bridge
#print axioms Paper7.DNNF.OrdinaryTree.Binary.ordered_bridge_valid
