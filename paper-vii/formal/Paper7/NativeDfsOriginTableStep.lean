import Paper7.NativeDfsOriginTableUpdate
import Paper7.NativeDfsFileOperations
import Paper7.NativeDfsLeafProductLoop

/-! The original row records form a self-delimiting stream. One
physical step reads its first record and its saved full accumulator,
then either returns the answer or advances to the actual remaining
records. -/
noncomputable section
namespace Paper7.NativeDfsOrigin.Table
open NativeBinary FinitePrecision PermissionCoordinateInput NativeDfsControl.Files

def recordFile {q:Parent}:List (Entry q)→List Bool
  | []=>[]
  | r::rs=>pair r.source (recordFile rs)

theorem record_empty {q:Parent} (rs:List (Entry q)):(recordFile rs).length=0 ↔ rs.length=0:=by
  cases rs with
  | nil=>rfl
  | cons r rs=>simp only [recordFile,NativeDfsLeaf.Product.pair_size,List.length_cons];omega

theorem record_count {q:Parent} (rs:List (Entry q)):rs.length≤(recordFile rs).length:=by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>simp only [recordFile,NativeDfsLeaf.Product.pair_size,List.length_cons];omega

theorem record_drop {q:Parent} (rs:List (Entry q)) (j:ℕ):
    (recordFile (rs.drop j)).length≤(recordFile rs).length:=by
  induction rs generalizing j with
  | nil=>simp only [List.drop_nil,recordFile];rfl
  | cons r rs ih=>
    cases j with
    | zero=>rfl
    | succ j=>
      rw [List.drop_succ_cons,recordFile,NativeDfsLeaf.Product.pair_size]
      have short:=ih j
      omega

def accumulate {q:Parent} (z:ℕ→FinitePrecision.Word (q.B+q.p)) (r:Entry q):ℕ→FinitePrecision.Word (q.B+q.p):=
  fun i=>multiplier q.B q.p (numerator r.row) (denominator r.row)*((r.x i).val:FinitePrecision.Word (q.B+q.p))+z i

def fold {q:Parent} (rs:List (Entry q)) (z:ℕ→FinitePrecision.Word (q.B+q.p)):=rs.foldl accumulate z

def state {q:Parent} (rs:List (Entry q)) (z:ℕ→FinitePrecision.Word (q.B+q.p)):List Bool:=
  pair (recordFile rs) (words (q.B+q.p) q.C z)

theorem state_size {q:Parent} (rs:List (Entry q)) (z:ℕ→FinitePrecision.Word (q.B+q.p)):
    (state rs z).length=2*(recordFile rs).length+q.C*(q.B+q.p)+1:=by
  rw [state,NativeDfsLeaf.Product.pair_size,bytes]

structure LineStep where
  parent:Parent
  head:Entry parent
  tail:List (Entry parent)
  acc:ℕ→FinitePrecision.Word (parent.B+parent.p)

namespace LineStep
def update (a:LineStep):Update:=⟨a.parent,a.head,a.acc⟩
def source (a:LineStep):List Bool:=false::state (a.head::a.tail) a.acc
def answer (a:LineStep):List Bool:=a.update.output
def result (a:LineStep):List Bool:=if a.tail.length=0 then true::a.answer else
  false::state a.tail (accumulate a.acc a.head)

theorem saved:Prints source (fun a=>state (a.head::a.tail) a.acc):=dropOne (fun _:LineStep=>false) _

theorem updated:Prints source answer:=by
  have request:=saved.first.first.both saved.second
  exact request.then_ (Update.ordinary.reindex update)

theorem finish:Prints (fun a:LineStep=>pair a.answer a.source) result:=by
  have original_:Prints (fun a:LineStep=>pair a.answer a.source) (fun a=>state (a.head::a.tail) a.acc):=
    ((copy _).second).then_ saved
  have remaining:=original_.first.second
  have value:Prints (fun a:LineStep=>pair a.answer a.source) answer:=(copy _).first
  have go:=remaining.both value
  apply (remaining.ifEmpty (value.tag true) (go.tag false)).congr
  intro a
  simp only [record_empty,result]
  rfl

theorem ordinary:Prints source result:=updated.concurrent.then_ finish

end LineStep
end Paper7.NativeDfsOrigin.Table
#print axioms Paper7.NativeDfsOrigin.Table.LineStep.ordinary
