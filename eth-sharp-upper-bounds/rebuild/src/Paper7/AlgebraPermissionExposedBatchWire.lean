import Paper7.AlgebraPermissionExposedGuardBatch
import Paper7.AlgebraPermissionExposedQueryWire

/-! The selected standard wire contains each original signed file once,
with its own detectable end. Empty cases have an empty list of queries.
Fixed internal storage beyond the last request has no output symbols. -/
namespace Paper7.PermissionExposedBatchWire
open DefinitionalCNF PermissionDiagonalOrder PermissionExposedSheetBudget PermissionExposedQueryBatch
  PermissionExposedPairStream PermissionExposedQueryWire PermissionExposedQueryAt PermissionTransferTables
open scoped Classical
attribute [local instance] Classical.propDecidable

noncomputable def files {n:ℕ} (F:CNF (Fin n)) (h:ℕ):List (List Bool):=
  if h=0 then [] else if []∈F then [] else (List.range (nrow h)).map (contents F h)
def pairs (xs:List (List Bool)) (k:ℕ):List Pair_:=xs.flatMap fun p=>frame p k
def count (A:ℕ):=nrow A*(3*bytes A+1)
def extent (A:ℕ):=nrow A*span (bytes A)
theorem twice (A:ℕ):2*count A=extent A:=by unfold count extent span;ring
theorem mono_rows {a b:ℕ} (h:a≤b):nrow a≤nrow b:=
  Nat.mul_le_mul (Nat.add_le_add_right h 1) (Nat.mul_le_mul (Nat.add_le_add_right h 1) (Nat.add_le_add_right h 1))
theorem number {n:ℕ} (F:CNF (Fin n)) (h:ℕ):
    (files F h).length=if h=0 ∨ []∈F then 0 else nrow h:=by
  by_cases e:h=0 <;> by_cases z:[]∈F <;> simp [files,e,z]
theorem before {n:ℕ} (F:CNF (Fin n)) (h A:ℕ) (hh:h≤A):
    (files F h).length≤nrow A:=by rw [number];split;exact Nat.zero_le _;exact mono_rows hh
theorem fit {n:ℕ} (F:CNF (Fin n)) (h A:ℕ) (nv:n≤A) (nr:F.length≤A) (nh:total F≤A) (hh:h≤A):
    ∀p∈files F h,p.length≤bytes A:=by
  unfold files;split
  · simp
  · split
    · simp
    · intro p hp
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hp
      have small:=List.mem_range.mp hj
      let u:=axes h ⟨j,small⟩
      rw [contents,dif_pos small]
      exact PermissionExposedSheetBudget.fits F A _ _ _ nv nr nh
        ((Nat.le_of_lt_succ u.1.isLt).trans hh) ((Nat.le_of_lt_succ u.2.1.isLt).trans hh) ((Nat.le_of_lt_succ u.2.2.isLt).trans hh)

theorem pair_count (xs:List (List Bool)) (k:ℕ):(pairs xs k).length=xs.length*(3*k+1):=by
  induction xs with
  | nil=>simp only [pairs,List.flatMap_nil,List.length_nil,Nat.zero_mul]
  | cons x xs ih=>
    change (frame x k++pairs xs k).length=(xs.length+1)*(3*k+1)
    rw [List.length_append,frame_length,ih,Nat.add_mul xs.length 1,Nat.one_mul];omega

theorem main_raw {n:ℕ} (F:CNF (Fin n)) (A h:ℕ):
    raw (pairs (files F h) (bytes A))=PermissionExposedGuardBatch.content F A h:=by
  rw [files,PermissionExposedGuardBatch.content]
  by_cases z:h=0
  · rw [if_pos z,if_pos z];rfl
  rw [if_neg z,if_neg z]
  by_cases e:[]∈F
  · rw [if_pos e,if_pos e];rfl
  rw [if_neg e,if_neg e]
  simp only [pairs,List.flatMap_map,raw,List.flatMap_assoc]
  apply List.flatMap_congr;intro j _
  exact raw_frame (contents F h j) (bytes A)

theorem words (xs:List (List Bool)) (k:ℕ) (fit_:∀p∈xs,p.length≤k):
    selected (pairs xs k)=xs.flatMap word:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    change selected (frame x k++pairs xs k)=word x++xs.flatMap word
    rw [show selected (frame x k++pairs xs k)=selected (frame x k)++selected (pairs xs k) from List.flatMap_append,
      selected_frame x k (fit_ x (List.mem_cons_self ..)),ih (fun p hp=>fit_ p (List.mem_cons_of_mem x hp))]

theorem padded (x:List Bool) (n:ℕ) (b:Bool) (fit_:x.length≤n):
    PermissionExposedSentinel.pad x n b=x++List.replicate (n-x.length) b:=by
  apply List.ext_getElem (by rw [PermissionExposedSentinel.pad_length,List.length_append,List.length_replicate];omega)
  intro i hi hj
  simp only [PermissionExposedSentinel.pad,List.getElem_ofFn]
  by_cases in_:i<x.length
  · rw [List.getElem?_eq_getElem in_,List.getElem_append_left in_];rfl
  · rw [List.getElem?_eq_none (by omega),List.getElem_append_right (by omega),List.getElem_replicate];rfl

def full (ps:List Pair_) (n:ℕ):=ps++List.replicate (n-ps.length) (false,false)
theorem all_ (ps:List Pair_) (n:ℕ) (fit_:ps.length≤n):
    (full ps n).length=n ∧ raw (full ps n)=PermissionExposedSentinel.pad (raw ps) (2*n) false ∧
      selected (full ps n)=selected ps:=by
  have length_: (raw ps).length≤2*n:=by rw [raw_length];omega
  have diff:2*n-(raw ps).length=2*(n-ps.length):=by rw [raw_length];omega
  refine ⟨by rw [full,List.length_append,List.length_replicate];omega,?_,?_⟩
  · rw [padded _ _ _ length_,diff,full,raw,List.flatMap_append];exact congrArg (raw ps++·) (zeros _)
  · rw [full,PermissionExposedPairStream.selected,List.flatMap_append];exact (congrArg (selected ps++·) (empty_ _)).trans (List.append_nil ..)

#print axioms main_raw
#print axioms all_
end Paper7.PermissionExposedBatchWire
