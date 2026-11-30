import Paper7.NormalBarrierSparseWalshCITapeRecordTyped
import Paper7.MainUniformMeasurementEncoding
import Paper7.MainUniformWordFiles

/-! An adjacent-key reducer stores only the current key and its short
accumulator. It emits a standard record at each key change and flushes
the last key on the first blank. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.TapeGroup
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages MainUniform

abbrev Row:=Word×Word
abbrev Op:=Word→Word→Word
def bytes (r:Row):=Files.pair r.1 r.2
def ordinary (f:Op):=Computes bytes (fun r=>f r.1 r.2)
structure State where
  active:Bool
  row:Row
def initial:State:=⟨false,[],[]⟩
def data_ (s:State):=Files.pair [s.active] (bytes s.row)
def sameKey (s:State) (r:Row):Bool:=decide (s.row.1=r.1)
def next_ (f:Op) (s:State) (r:Row):State:=⟨true,if s.active && sameKey s r then (r.1,f s.row.2 r.2) else r⟩
def finish (s:State):Word:=if s.active then Scratch.Map.record (bytes s.row) else []
def write_ (s:State) (r:Row):Word:=if sameKey s r then [] else finish s
def spec (f:Op):TapeFold.Spec State Row:=⟨data_,bytes,fun _=>[],next_ f,write_,finish⟩

theorem boxed {α:Type} {s v:α→Word} (p:Computes s v):Computes s (Scratch.Map.record∘v):=
  (p.then_ (substitute v (fun b=>[true,b])).computes).append (constant s [false]).computes

theorem done_ {α:Type} {src:α→Word} {s:α→State} (h:Computes src (data_∘s)):
    Computes src (finish∘s) :=
  Loops.choose h.first (boxed h.second) (constant src []).computes

theorem local_ (f:Op) (runs:ordinary f):TapeFold.Ordinary (spec f) := by
  let src:=TapeFold.pair (spec f)
  let S:=fun r:State×Row=>r.1;let R:=fun r:State×Row=>r.2
  have orig:Computes src src:=(copy src).computes
  have st:Computes src (data_∘S):=orig.first
  have row:Computes src (bytes∘R):=orig.second
  have k:Computes src (fun a=>(R a).1):=row.first
  have same:Computes src (fun a=>[sameKey (S a) (R a)]):=MeasurementVector.equal_ st.second.first k
  have sameLive:Computes src (fun a=>[(S a).active && sameKey (S a) (R a)]):=by
    apply (Loops.choose st.first same (constant src [false]).computes).congr
    intro a;cases (S a).active <;>rfl
  have v:Computes src (fun a=>f (S a).row.2 (R a).2):=(st.second.second.both row.second).then_
    (runs.reindex (fun a=>((S a).row.2,(R a).2)))
  have chosen:Computes src (fun a=>bytes (next_ f (S a) (R a)).row):=by
    apply (Loops.choose sameLive (k.both v) row).congr;intro a;dsimp only [next_];split <;>rfl
  have state:Computes src (fun a=>data_ (next_ f (S a) (R a))):=(constant src [true]).computes.both chosen
  have w:Computes src (fun a=>write_ (S a) (R a)):=Loops.choose same (constant src []).computes (done_ st)
  exact ⟨(constant data_ []).computes,state,w,done_ (copy data_).computes⟩

def bins (f:Op) (s:State):List Row→List Row
  | []=>if s.active then [s.row] else []
  | r::rs=>(if s.active && !sameKey s r then [s.row] else [])++bins f (next_ f s r) rs
theorem emitted (f:Op) (s:State) (rs:List Row):
    TapeFold.result (spec f) s rs=Scratch.Map.records ((bins f s rs).map bytes) := by
  induction rs generalizing s with
  | nil=>cases h:s.active <;>simp [TapeFold.result,TapeFold.process,spec,bins,finish,h,Scratch.Map.records]
  | cons r rs ih=>
    let z:=TapeFold.process (spec f) (next_ f s r) rs
    have rest:z.2++finish z.1=Scratch.Map.records ((bins f (next_ f s r) rs).map bytes):=ih _
    change (write_ s r++z.2)++finish z.1=_
    rw [List.append_assoc,rest]
    cases a:s.active <;>cases m:sameKey s r <;>simp [write_,finish,bins,a,m,Scratch.Map.records]

theorem physical (f:Op) (runs:ordinary f):∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀(M:ℕ) (rs:List Row),
    TapeFold.sizes (spec f) M initial rs→(finish (TapeFold.process (spec f) initial rs).1).length≤M→
    let x:=RecordScan.file (data_ initial) (rs.map bytes)
    let y:=Scratch.Map.records ((bins f initial rs).map bytes)
    ∃t≤(x.length+y.length+4)*(A*(M+1)^e),FileCall.Returns D o (Fields.word x) (Fields.word y) t t := by
  obtain ⟨D,o,A,e,all⟩:=TapeFold.physical (spec f) (local_ f runs)
  refine ⟨D,o,A,e,?_⟩;intro M rs h final_
  have r:=all M initial rs h (Nat.zero_le _) final_
  simpa only [emitted,TapeFold.file] using r

end Paper7.NormalBarrier.SparseWalshCI.TapeGroup
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeGroup.physical

