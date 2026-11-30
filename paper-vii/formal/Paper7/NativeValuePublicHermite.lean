import Paper7.NativeValuePublicRowOrder
import Paper7.NativeValuePublicRounds

/-! The original parent file generates its own point and probe files,
interpolates each whole local chart, emits every original tapered
Hermite row in order, and runs the source common-denominator and
power-of-two cancellation on the complete table. -/
noncomputable section
namespace Paper7.NativeValueOracle.PublicHermite
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf
open NativeDfsOrigin.Table CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
attribute [local irreducible] Prints Computes Relative OneRound PermissionModulusLift.lifted
set_option maxHeartbeats 650000
theorem with_public {α:Type} {A:Files.Word→Bool} {s left right:α→Files.Word} (h:Post A s right) (l:Prints s left):
    Post A s (fun a=>pair (left a) (right a)):=by
  obtain ⟨r,c,k⟩:=h;let w:=fun a=>pair (s a) (r a)
  exact ⟨r,c,(((copy w).first.then_ l).computes.both k)⟩
variable {α:Type} (b:α→Level)
abbrev size_ (a:α):=PublicSweep.N (b a)
abbrev Fields_:=Σa,Fin (size_ b a)
def ix (v:Fields_ b):PublicSweep.Ix:=⟨b v.1,v.2⟩
def pts (v:Fields_ b):PublicLagrange.At:=PublicSweep.target (ix b v)
abbrev AllSources:=PublicLagrange.Sources (pts b)
abbrev sample_:=PublicLagrange.query (pts b)
def raw (a:α):Files.Word:=PublicSweep.raw (b a)
def output (a:α):Files.Word:=(b a).before.file
def item (v:Fields_ b):Files.Word:=PublicSweep.request (ix b v)
def record_ (v:Fields_ b):Files.Word:=recordFile ((b v.1).mesh.entries (b v.1).values (PublicSweep.pick (ix b v)))
def retained (v:Fields_ b):Files.Word:=PublicSweep.records (ix b v)
def table_ (a:α):Files.Word:=recordFile (b a).rs

theorem local_file:Prints (fun v:Fields_ b=>pair (PublicLagrange.file (pts b) v) (PublicLagrange.sampled (pts b v)).data) (record_ b):=by
  let s:=fun v:Fields_ b=>pair (PublicLagrange.file (pts b) v) (PublicLagrange.sampled (pts b v)).data
  have sample:Prints s (fun v=>(PublicLagrange.sampled (pts b v)).file):=(copy s).first.second.both (copy s).second
  exact sample.then_ (Sampled.collected.reindex (fun v=>PublicLagrange.sampled (pts b v)))

theorem each {F:Input→ℕ} (points:OneRound (CountBits.oracle F) (ModeSample.file (sample_ b)) (ModeSample.value (sample_ b))):
    Post (CountBits.oracle F) (item b) (retained b):=by
  let s:=PublicLagrange.file (pts b)
  have step:Post (CountBits.oracle F) s (record_ b):=⟨_,PublicLagrange.ordinates (pts b) points,(local_file b).computes⟩
  exact (Post.before (PublicSweep.source.reindex (ix b)) step).admit (PublicSweep.flag.reindex (ix b))

theorem ordinary_each (hyp:CountsInFP) (roots:AllSources b):Prints (item b) (retained b):=by
  let asked:=pts b;let s:=PublicLagrange.file asked;let read_:=ModeSample.ordinary (PublicLagrange.query asked) hyp roots
  have all_:=ChoiceGrid.collect s (PublicLagrange.size_ asked) (fun a j=>ModeSample.word (PublicLagrange.query asked ⟨a,j⟩))
    (PublicLagrange.count_.reindex asked) read_
  have values:=all_.congr (fun a=>PublicLagrange.spelling (asked a))
  have records:=((copy s).both values).then_ (local_file b)
  exact MaskFile.choose (PublicSweep.flag.reindex (ix b)) ((PublicSweep.source.reindex (ix b)).then_ records) (constant (item b) [])

theorem decode:Computes (fun a=>pair (b a).z.file (table_ b a)) (output b):=by
  let done_:=fun a=>(b a).mesh.finished (b a).rs
  have op:Computes Recovery.Completed.source (fun p=>p.problem.output):=
    Recovery.Completed.requested.computes.then_ (Recovery.recovered.reindex Recovery.Completed.problem)
  exact (op.reindex done_).congr (fun a=>(b a).answer)

theorem original (O:Input→ℕ) (std:CountCompiler.IsCount O) (roots:AllSources b):
    ∃F:Input→ℕ,Complexity.SharpP (CountBits.oracle O) F ∧ Relative (CountBits.oracle F) (raw b) (output b):=by
  obtain ⟨F,member,op⟩:=ModeSample.original (sample_ b) O std roots
  have sweep:=Post.many (raw b) (size_ b) (fun a j=>retained b ⟨a,j⟩) (PublicSweep.high.reindex b) (each b op)
  have rows:Post (CountBits.oracle F) (raw b) (table_ b):=sweep.congr (fun a=>PublicSweep.stream (b a))
  exact ⟨F,member,((with_public rows (copy (raw b)).second).after (decode b)).real F⟩

theorem ordinary (hyp:CountsInFP) (roots:AllSources b):Prints (raw b) (output b):=by
  let s:=raw b
  have whole:=ChoiceGrid.collect s (size_ b) (fun a j=>retained b ⟨a,j⟩) (PublicSweep.high.reindex b) (ordinary_each b hyp roots)
  have rows:Prints s (table_ b):=whole.congr (fun a=>PublicSweep.stream (b a))
  exact ((copy s).second.both rows).then_ (Capped.totalize (decode b))

end Paper7.NativeValueOracle.PublicHermite
#print axioms Paper7.NativeValueOracle.PublicHermite.original
#print axioms Paper7.NativeValueOracle.PublicHermite.ordinary
