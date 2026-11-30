import Paper7.AlgebraBridgeOrdinaryTables
import Mathlib.Data.Finset.Sort

/-! The compact child vertex numbering is the actual increasing
enumeration of its mask, recovered by counting preceding active bits.
Its inverse is a unique finite sum, suitable for physical table reads. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary.Subset
open Finset

def position {n:ℕ} (S:Finset (Fin n)) (x:Fin n):ℕ:=(S.filter (fun y=>y<x)).card
def number {n:ℕ} (S:Finset (Fin n)):Fin S.card↪o Fin n:=S.orderEmbOfFin rfl

theorem numbered_mem {n:ℕ} (S:Finset (Fin n)) (i:Fin S.card):number S i∈S:=
  S.orderEmbOfFin_mem rfl i

theorem every {n:ℕ} (S:Finset (Fin n)) {x:Fin n} (hx:x∈S):∃i,number S i=x:=by
  let i:Fin S.card:=(S.orderIsoOfFin rfl).symm ⟨x,hx⟩
  exact ⟨i,congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x,hx⟩)⟩

theorem position_number {n:ℕ} (S:Finset (Fin n)) (i:Fin S.card):position S (number S i)=i.val:=by
  have previous:S.filter (fun x=>x<number S i)=(Finset.Iio i).map (number S).toEmbedding:=by
    ext x
    simp only [Finset.mem_filter,Finset.mem_map,Finset.mem_Iio]
    constructor
    · rintro ⟨hx,lt⟩
      obtain ⟨j,rfl⟩:=every S hx
      exact ⟨j,(number S).lt_iff_lt.mp lt,rfl⟩
    · rintro ⟨j,lt,rfl⟩
      exact ⟨numbered_mem S j,(number S).strictMono lt⟩
  unfold position
  rw [previous,Finset.card_map]
  simp

theorem position_injective {n:ℕ} (S:Finset (Fin n)) {x y:Fin n}
    (hx:x∈S) (hy:y∈S) (same:position S x=position S y):x=y:=by
  obtain ⟨i,rfl⟩:=every S hx
  obtain ⟨j,rfl⟩:=every S hy
  rw [position_number,position_number] at same
  exact congrArg (number S) (Fin.ext same)

theorem position_lt {n:ℕ} (S:Finset (Fin n)) {x:Fin n} (hx:x∈S):position S x<S.card:=by
  obtain ⟨i,rfl⟩:=every S hx
  rw [position_number]
  exact i.isLt

theorem select_iff {n:ℕ} (S:Finset (Fin n)) (i:Fin S.card) (x:Fin n):
    (x∈S ∧ position S x=i.val) ↔ x=number S i:=by
  constructor
  · rintro ⟨hx,hp⟩
    exact position_injective S hx (numbered_mem S i) (hp.trans (position_number S i).symm)
  · rintro rfl
    exact ⟨numbered_mem S i,position_number S i⟩

theorem selected_sum {n:ℕ} (S:Finset (Fin n)) (i:Fin S.card):
    (∑x:Fin n,if x∈S ∧ position S x=i.val then x.val else 0)=(number S i).val:=by
  simp only [select_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem position_sum {n:ℕ} (S:Finset (Fin n)) (x:Fin n):
    position S x=∑y:Fin n,if y∈S ∧ y<x then 1 else 0:=by
  simp only [position,Finset.sum_boole,Nat.cast_id]
  congr 1
  ext y
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

end Paper7.PermissionBridgeOrdinary.Subset
#print axioms Paper7.PermissionBridgeOrdinary.Subset.position_number
#print axioms Paper7.PermissionBridgeOrdinary.Subset.selected_sum
