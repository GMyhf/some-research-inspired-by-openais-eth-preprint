import NativeTestProjection
import TrackGather
import ActualPascal
import Paper7.NativePublicBinaryFiles

/-! Build the actual E=0 test archive. It retains one received support
word, reads each static test descriptor, projects its selected
incidences, writes its exact binary CP74 vertex identifier and stamps
the produced monomial-query record. No selected masks are supplied. -/
noncomputable section
namespace SharpETH.Compact.NativeTestBook
open Paper7 NativeDfsControl.Files NativeDfsControl.Archive
open SharpETH.Compact.ActualTrack
open NativeDfsNetwork.Directory.Creation.Assemble
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure Job where
  more : Nat
  w : Nat
  p : Nat
  d : Nat
  Y : Nat
  data : Fin w→Bool
  item : Fin (more+1)→NativeTestProjection.Item w
  fits : ∀i,(item i).terms.length≤Y

def Job.query (a : Job) (i : Fin (a.more+1)) : NativeTestProjection.Query :=
  ⟨a.w,a.data,a.item i⟩
def Job.row (a : Job) (i : Fin (a.more+1)) :=
  pair (List.ofFn (a.item i).flags) (a.query i).bank
def Job.exactJob (a : Job) : IsolatedProduct.Job :=
  ⟨a.more+1,a.p,a.d,a.Y,fun i=>(a.query i).job,a.fits⟩
def Job.frames (a : Job) : List (Frame (a.more+1)) :=
  (List.finRange (a.more+1)).map (fun i=>(TrackedLocalCall.key a.more i.val,a.row i))
def Job.input (a : Job) := pair (tally a.more) (pair (book a.frames) (List.ofFn a.data))

abbrev Site := Job × Nat
def Site.file (s : Site) := pair s.1.input (tally s.2)
def Site.i (s : Site) : Fin (s.1.more+1) :=
  ⟨min s.1.more s.2,Nat.lt_succ_of_le (min_le_left ..)⟩
def Site.output (s : Site) :=
  stamp (CircuitEncoding.Code.field s.1.exactJob.width s.i.val)
    (s.1.query s.i).job.mono

theorem slot_ (a : Job) (i : Fin (a.more+1)) :
    read_ (TrackedLocalCall.key a.more i.val) a.frames = a.row i := by
  have h (ls : List (Fin (a.more+1))) (nd : ls.Nodup) :
      read_ (TrackedLocalCall.key a.more i.val)
        (ls.map (fun j=>(TrackedLocalCall.key a.more j.val,a.row j))) =
          if i∈ls then a.row i else [] := by
    induction ls with
    | nil => rfl
    | cons j js ih =>
      change (if TrackedLocalCall.key a.more i.val=TrackedLocalCall.key a.more j.val
        then a.row j else []) ++ read_ _ _ = _
      rw [ih nd.of_cons]
      by_cases e : i=j
      · subst j
        simp [(List.nodup_cons.mp nd).1]
      · have k : TrackedLocalCall.key a.more i.val≠TrackedLocalCall.key a.more j.val := by
          intro h
          apply e
          apply Fin.ext
          exact (TrackedLocalCall.key_eq _ _ _
            (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)).mp h
        rw [if_neg k]
        simp [e]
  unfold Job.frames
  rw [h _ (List.nodup_finRange _),if_pos (List.mem_finRange _)]

theorem indexed : Prints Site.file Site.output := by
  let src := copy Site.file
  have more : Prints Site.file (fun s : Site=>tally s.1.more) := src.first.first
  have cnt := more.successor
  have index : Prints Site.file (fun s : Site=>tally s.i.val) :=
    ActualPascal.smaller more src.second
  have label := PascalFrame.cut cnt index (fun s => Nat.le_of_lt_succ s.i.isLt)
  let F := fun s : Site => s.1.frames
  let K := fun s : Site => TrackedLocalCall.key s.1.more s.i.val
  have row : Prints Site.file (fun s=>s.1.row s.i) := by
    apply ((label.both src.first.second.first).then_
      (read_book (fun s : Site=>s.1.more+1) K F)).congr
    intro s
    exact slot_ _ _
  let Q := fun s : Site => s.1.query s.i
  have prepare : Prints Site.file (fun s=>(Q s).src) :=
    (row.first.both src.first.second.second).both row.second
  have mono := prepare.then_ (NativeTestProjection.prints_job.reindex Q)
  have dims (i : Fin 1) : Prints Site.file (fun s=>tally ((fun _ : Fin 1=>s.1.more+1) i)) := cnt
  have width : Prints Site.file (fun s=>tally s.1.exactJob.width) := by
    apply (term Site.file (by decide:1≤252) (fun s : Site=>fun _=>s.1.more+1) dims
      (((Term.constant 7).times (.var 0)).plus (.constant 1))).congr
    intro s
    change tally (((Term.constant 7).times (.var 0)).eval (fun _ : Fin 1=>s.1.more+1)+1)=_
    rw [Term.times_value]
    rfl
  have digits := NativePublicNumbers.binary_from Site.file (fun s : Site=>s.1.exactJob.width)
    (fun s : Site=>s.i.val) (fun s : Site=>s.i.isLt.trans_le (IsolatedProduct.cap s.1.exactJob)) width index
  exact (digits.both mono).then_ (annotated
    (fun s : Site=>CircuitEncoding.Code.field s.1.exactJob.width s.i.val)
    (fun s : Site=>(Q s).job.mono))

theorem from_bits : Computes (fun a : Job=>limitInput a.more a.input)
    (fun a=>book a.exactJob.frames) := by
  have h := gather Job.input Job.more (fun a j=>Site.output (a,j)) indexed.computes
  apply h.congr
  intro a
  unfold gathered IsolatedProduct.Job.frames frames book
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro j hj
  have k : j<a.more+1 := List.mem_range.mp hj
  simp only [Site.output,Site.i,min_eq_right (Nat.le_of_lt_succ k),CircuitEncoding.Code.field]
  rw [IsolatedProduct.Job.payload,dif_pos (show j<a.exactJob.n from k)]
  rfl

#print axioms slot_
#print axioms indexed
#print axioms from_bits
end SharpETH.Compact.NativeTestBook
