import Paper7.RegionDeploymentTransitions
import Paper7.RegionTableSmallBound
/-! Count all occupied predecessor bits, including their physical keys. The
clock proof uses this peak file length only as an ordinary polynomial factor. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Source
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf
open scoped BigOperators

def slotWidth (U:ℕ):ℕ:=(NativeIntegerCRT.width U+1)*(width U+1)
def tapeLength (x:Source):ℕ:=20*(x.limit+1)+x.total*slotWidth x.limit

theorem region_budget (x:Source) {v:ℕ} (live:v<x.rows.length):(x.region v).budget≤x.limit:=by
  have id:x.region v=x.rows[v]:=by simp [region,live]
  rw [id];exact (row_charge _ 1).trans ((x.extent _ (List.getElem_mem live)).1)

theorem file_width (x:Source) (f:x.Values) {v:ℕ} (live:v<x.rows.length) (j:ℕ):
    (f v j).file.length≤NativeIntegerCRT.width x.limit+1:=by
  simp only [Cell.file,NativeCRTIntegerFile.file,List.length_cons,NativeCRTMergeFile.padded,
    List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero]
  have le:=x.region_budget live
  unfold NativeIntegerCRT.width NormalBarrier.Isolation.cap;gcongr

theorem book_append (s:Sheet U) (q:Key U) (w:Word):
    (bank (s++[(q,w)])).length=(bank s).length+w.length*(width U+1):=by
  simp only [bank,frames_,List.map_append,List.map_singleton,Archive.book,List.flatMap_append,List.flatMap_singleton,
    List.length_append,Archive.row_cost,List.length_ofFn]

theorem bank_bound (x:Source) (f:x.Values) (t:ℕ) (live:t≤x.total):
    (bank (x.earlier f t)).length≤t*slotWidth x.limit:=by
  induction t with
  | zero=>rw [Nat.zero_mul];rfl
  | succ t ih=>
    have prev:=ih (by omega)
    have bound:=x.file_width f (x.current_live (show t<x.total by omega)) (x.cursor t)
    rw [append_slot,slot_,book_append,Nat.succ_mul]
    exact Nat.add_le_add prev (Nat.mul_le_mul_right _ bound)

theorem tail_length (xs:List Region) (n:ℕ):(tailFile (xs.drop n)).length≤(tailFile xs).length:=by
  induction n generalizing xs with
  | zero=>rfl
  | succ n ih=>cases xs with
    | nil=>rfl
    | cons r xs=>exact (ih xs).trans (by rw [tail_cons,Product.pair_size];omega)

theorem row_length (x:Source) (f:x.Values) {t:ℕ} (active:t<x.total):(x.item f t).state.length≤x.tapeLength:=by
  let v:=x.vertex t;have live:v<x.rows.length:=x.current_live active
  have b:=x.bank_bound f t active.le
  have b':(bank (x.earlier f t)).length≤x.total*slotWidth x.limit:=b.trans (Nat.mul_le_mul_right _ active.le)
  have part:(tailFile (x.region v::x.rows.drop (v+1))).length≤x.limit:=by
    rw [←x.region_at live];apply (tail_length x.rows v).trans
    unfold limit original tailFile;rw [Product.pair_size];omega
  have vsmall:v≤x.limit:=live.le.trans x.all_count
  have psmall:=(x.port_limit v)
  have src:x.original.length≤x.limit:=by unfold limit;omega
  change (pair (pair (tally x.limit) x.original) (pair (tally v) (pair (tailFile (x.region v::x.rows.drop (v+1)))
    (pair (MaskFile.mask (x.region v).ports (x.cursor t)) (bank (x.earlier f t)))))).length≤_
  simp only [Product.pair_size,tally,List.length_replicate,MaskFile.size];unfold tapeLength;omega

theorem state_length (x:Source) (f:x.Values) (t:ℕ):(x.state f t).length≤x.tapeLength:=by
  unfold state;split
  · exact x.row_length f ‹_›
  · exact (x.bank_bound f x.total le_rfl).trans (Nat.le_add_left ..)

theorem offset_sum (x:Source) (n:ℕ):x.offset n=∑i∈Finset.range n,x.entries i:=by
  induction n with
  | zero=>simp [offset]
  | succ n ih=>rw [Finset.sum_range_succ];change x.offset n+_= _;rw [ih]

theorem small_count (x:Source) (b:ℕ) (short:∀v<x.rows.length,((x.region v).ports:ℝ)≤b*Real.logb 2 x.limit):
    x.total≤x.limit^(b+1):=by
  let U:=x.limit;have large:2≤U:=by change 2≤x.original.length+2;omega
  have bound:=Tables.short_cells U b (fun v:Fin x.rows.length=>(x.region v.val).ports) x.all_count large (fun v=>short v.val v.isLt)
  change (∑v:Fin x.rows.length,x.entries v.val)≤U^(b+1) at bound
  rw [Fin.sum_univ_eq_sum_range x.entries] at bound
  change x.offset x.rows.length≤_;rwa [offset_sum]

end Paper7.RegionHierarchy.Deployment.Source
#print axioms Paper7.RegionHierarchy.Deployment.Source.state_length
#print axioms Paper7.RegionHierarchy.Deployment.Source.small_count
