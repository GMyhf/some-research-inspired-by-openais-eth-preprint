import Paper7.NormalBarrierSparseWalshCICollisionMass
import Mathlib.Data.List.Sort

/-! Keep the first k addresses of a stable descending mergesort on an
explicit candidate list. Among all subsets of at most k candidates,
the retained addresses maximize the captured nonnegative weight. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Largest
open Finset
open scoped Classical BigOperators
variable {I : Type*} [DecidableEq I]

def sorted (f : I→ℕ) (xs : List I) := xs.mergeSort (fun i j=>decide (f j≤f i))
def top (f : I→ℕ) (xs : List I) (k : ℕ) := ((sorted f xs).take k).toFinset

omit [DecidableEq I] in
theorem perm (f : I→ℕ) (xs : List I) : (sorted f xs).Perm xs := List.mergeSort_perm .. 

omit [DecidableEq I] in
theorem order (f : I→ℕ) (xs : List I) : (sorted f xs).Pairwise (fun i j=>f j≤f i) := by
  have h:=List.sorted_mergeSort (le:=fun i j:I=>decide (f j≤f i))
    (fun a b c ab bc=>by simpa using (le_trans (by simpa using bc : f c≤f b) (by simpa using ab : f b≤f a)))
    (fun a b=>by by_cases z:f a≤f b <;> simp [z,le_of_not_ge]) xs
  simpa only [decide_eq_true_eq] using h

theorem size (f : I→ℕ) (xs : List I) (k : ℕ) (unique : xs.Nodup) :
    (top f xs k).card=min k xs.length := by
  have ns := (perm f xs).nodup_iff.mpr unique
  rw [top,List.toFinset_card_of_nodup ((List.take_sublist k _).nodup ns),List.length_take,(perm f xs).length_eq]

theorem pieces (A B : Finset I) (f : I→ℕ) :
    (∑i∈A\B,f i)+(∑i∈A∩B,f i)=∑i∈A,f i := by
  have dj : Disjoint (A\B) (A∩B) := Finset.disjoint_left.mpr (fun _ h j=>(mem_sdiff.mp h).2 ((mem_inter.mp j).2))
  rw [←sum_union dj]
  have eq : A\B ∪ A∩B=A := by ext i;by_cases hb:i∈B <;> simp [hb]
  rw [eq]

theorem exchange (T U : Finset I) (f : I→ℕ) (enough : U.card≤T.card)
    (larger : ∀a∈U\T,∀b∈T\U,f a≤f b) : ∑i∈U,f i≤∑i∈T,f i := by
  let M:=(U\T).sup f
  have count : (U\T).card≤(T\U).card:=card_sdiff_le_card_sdiff_iff.mpr enough
  have tail_le : (∑i∈U\T,f i)≤∑i∈T\U,f i := by
    calc
      _≤∑_i∈U\T,M := sum_le_sum (fun i hi=>le_sup hi)
      _=(U\T).card*M := by simp
      _≤(T\U).card*M := Nat.mul_le_mul_right _ count
      _=∑_i∈T\U,M := by simp
      _≤_ := sum_le_sum (fun j hj=>Finset.sup_le (fun i hi=>larger i hi j hj))
  have u:=pieces U T f
  have t:=pieces T U f
  rw [inter_comm T U] at t
  omega

theorem optimal (f : I→ℕ) (xs : List I) (unique : xs.Nodup) (k : ℕ) (U : Finset I)
    (within : U⊆xs.toFinset) (budget : U.card≤k) : (∑i∈U,f i)≤∑i∈top f xs k,f i := by
  have cap := card_le_card within
  rw [List.toFinset_card_of_nodup unique] at cap
  apply exchange _ _ _ ((le_min budget cap).trans_eq (size f xs k unique).symm)
  intro a ha b hb
  have out : a∉(sorted f xs).take k := fun hm=>(mem_sdiff.mp ha).2 (List.mem_toFinset.mpr hm)
  have in_ : a∈sorted f xs := (perm f xs).mem_iff.mpr (List.mem_toFinset.mp (within (mem_sdiff.mp ha).1))
  have front : b∈(sorted f xs).take k := List.mem_toFinset.mp (mem_sdiff.mp hb).1
  rw [←List.take_append_drop k (sorted f xs),List.mem_append] at in_
  have ord:=order f xs
  rw [←List.take_append_drop k (sorted f xs),List.pairwise_append] at ord
  exact ord.2.2 b front a (in_.resolve_left out)

end Paper7.NormalBarrier.SparseWalshCI.Largest
#print axioms Paper7.NormalBarrier.SparseWalshCI.Largest.optimal
