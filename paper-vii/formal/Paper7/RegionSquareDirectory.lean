import Paper7.RegionHierarchyDemand
import Paper7.NativeDfsArchiveIndex
import Paper7.NativePublicBinaryFiles
/-! An indexed explicit file of arbitrary signed-clause or block records.
The directory contains the literal source data and their row numbers. -/
noncomputable section
namespace Paper7.RegionHierarchy.Square
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Archive FiniteThreshold

def totalize (f:Fin n→Word) (j:ℕ):Word:=if h:j<n then f ⟨j,h⟩ else []
def directory (f:Fin n→Word):Word:=book (frames n n (totalize f))

theorem read_directory {α:Type} (src:α→Word) (n:α→ℕ) (f:(x:α)→Fin (n x)→Word) (i:(x:α)→Fin (n x))
    (count:Prints src (fun x=>tally (n x))) (index:Prints src (fun x=>tally (i x).val))
    (data_:Prints src (fun x=>directory (f x))):Prints src (fun x=>f x (i x)):=by
  have key:=NativePublicNumbers.binary_from src n (fun x=>(i x).val)
    (fun x=>(i x).isLt.trans Nat.lt_two_pow_self) count index
  let keys:=fun x=>digits (n x) (i x).val
  let fs:=fun x=>frames (n x) (n x) (totalize (f x))
  have file:Prints src (fun x=>pair (List.ofFn (keys x)) (book (fs x))):=key.both data_
  apply (file.then_ (read_book n keys fs)).congr;intro x
  apply (slot (n x) (n x) (i x).val (totalize (f x)) (i x).isLt Nat.lt_two_pow_self.le).trans
  exact dif_pos (i x).isLt

theorem directory_size {n:ℕ} {f:Fin n→Word} (B:ℕ) (bound:∀i,(f i).length≤B):
    (directory f).length≤n*((n+1)*B):=by
  have each (j:ℕ) (hj:j<n):(stamp (List.ofFn (digits n j)) (totalize f j)).length≤(n+1)*B:=by
    rw [totalize,dif_pos hj]
    rw [stamp,List.length_flatMap]
    simp only [List.length_append,List.length_ofFn,List.length_cons,List.length_nil,Nat.zero_add,List.map_const',List.sum_replicate_nat]
    simpa only [Nat.mul_comm B] using Nat.mul_le_mul_right (n+1) (bound ⟨j,hj⟩)
  change (book (frames n n (totalize f))).length≤_
  simp only [book,frames,List.flatMap_map,List.length_flatMap]
  have cap:=ReductionCalls.bounded_sum (List.range n)
    (fun j=>(stamp (List.ofFn (digits n j)) (totalize f j)).length) ((n+1)*B)
    (fun j hj=>each j (List.mem_range.mp hj))
  simpa only [List.length_range] using cap

end Paper7.RegionHierarchy.Square
#print axioms Paper7.RegionHierarchy.Square.read_directory
#print axioms Paper7.RegionHierarchy.Square.directory_size
