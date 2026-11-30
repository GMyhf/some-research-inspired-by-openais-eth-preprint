import Paper7.NormalBarrierBucketFile
import Paper7.NormalBarrierFieldCoordinates

/-! The polynomial-time bucket file uses exactly the complete original
V-coordinate output, in its physical order. Its true bits are exactly
the observed odd buckets of the privately owned original relation. -/
noncomputable section
namespace Paper7.NormalBarrier.Isolation.BucketFile
open NativeDfsControl NativeDfsControl.Files PermissionCoordinateInput
open scoped BigOperators Classical

def coefficients {ell : ℕ} (x : Trunc ell) : Word:=
  List.ofFn (fun j:Fin ell=>QuadraticVerifier.SelectedIndex.bitEquiv.symm (coordinate x j.val))

theorem complete_word {ell : ℕ} (x : Trunc ell) :
    words 1 ell (coordinate x)=coefficients x := by
  unfold words coefficients
  rw [←List.map_coe_finRange,List.flatMap_map]
  simp_rw [FieldBridge.one_byte]
  rw [←List.map_eq_flatMap]
  exact List.ofFn_eq_map.symm

def original {ell : ℕ} (x : Trunc ell) (p : ℕ) (pos : 0<p) : Input:=⟨p,pos,coefficients x⟩

theorem folding {ell : ℕ} (x : Trunc ell) (p : ℕ) (pos : 0<p) (r : ℕ) :
    value ((original x p pos).bit r)=fold x p r := by
  rw [exact_row]
  change (∑j:Fin (coefficients x).length,
    if j.val%p=r then value ((coefficients x)[j.val]?.getD false) else 0)=_
  rw [Fin.sum_univ_eq_sum_range (fun j=>if j%p=r then value ((coefficients x)[j]?.getD false) else 0)
    (coefficients x).length]
  rw [show (coefficients x).length=ell from List.length_ofFn]
  unfold fold
  apply Finset.sum_congr rfl
  intro j hj
  have inside:j<ell:=Finset.mem_range.mp hj
  simp [coefficients,inside,value]

theorem true_iff (b : Bool) : value b≠0 ↔ b=true := by cases b <;>decide

theorem membership {E S : Type} [Fintype E] [Fintype S] [DecidableEq S] {w : ℕ}
    (H : OwnedLocals.Model E S w) (p : ℕ) (pos : 0<p) (r : Fin p) :
    (original (OwnedIsolation.rootVector H p) p pos).bit r.val=true ↔ r.val∈OwnedIsolation.observed H p := by
  rw [←true_iff,folding]
  simp only [OwnedIsolation.observed,Finset.mem_filter,Finset.mem_range,r.isLt,true_and]

end Paper7.NormalBarrier.Isolation.BucketFile
#print axioms Paper7.NormalBarrier.Isolation.BucketFile.complete_word
#print axioms Paper7.NormalBarrier.Isolation.BucketFile.membership
