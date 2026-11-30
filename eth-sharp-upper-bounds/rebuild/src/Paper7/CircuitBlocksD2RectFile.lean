import Paper7.CircuitBlocksD2RectWords
import Paper7.NativeD2ReplyFile

namespace Paper7.CircuitBlocks.Boundary.Monomial.Batch
open NativeBinary NativePhysicalSlots.Stream CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeD2ReplySource WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat

def wordWidth:Term 3:=.var 1
def vertices:Term 3:=.var 2
def readerBound:Term 3:=(((countT.plus lenT).plus wordWidth).plus vertices).plus ((Term.var 0).plus (.constant 1))
def readerPre:=book wordWidth vertices countT
def readerTop:=top (countCells wordWidth vertices countT)
def readerPlan:=NativeGraphFrame.frame (by decide:3≤252) (fun i=>NativeGraphFrame.unary (by decide:3≤252) i ((.var i):Term 3))
  (rectangle countT lenT wordWidth vertices)
def replySource (B n v:ℕ) (c:ℕ→ℕ→ℕ):Input:=
  RawFamily.binarySource (by decide:3≤252) (parameters B n v) (gathered n v c (NativeD2ReplySource.count B))

theorem reader_bound (B n v:ℕ):readerBound.eval (parameters B n v)=NativeD2ReplySource.count B+length B v+n+v+(B+1):=by
  change countT.eval _+lenT.eval _+n+v+(B+1)=_
  rw [count_value,length_value]

theorem reader_value (B n v:ℕ) (c:ℕ→ℕ→ℕ):
    let z:=parameters B n v;let xs:=gathered n v c (NativeD2ReplySource.count B)
    text_ (readerBound.eval z) (rows 0 (memory xs) (readerPre.rows z)) (readerTop.eval z) readerPlan z=
      Fields.bits (NativeD2ReplyInteger.source B n v (cleaned v c)):=by
  let z:=parameters B n v;let Q:=NativeD2ReplySource.count B;let L:=length B v;let W:=sectionSize n v Q;let A:=Q*W
  let xs:=gathered n v c Q;let mid:=rows 0 (memory xs) (readerPre.rows z);let U:=readerBound.eval z
  have qs:countT.eval z=Q:=count_value ..
  have ls:lenT.eval z=L:=length_value ..
  have ns:wordWidth.eval z=n:=rfl
  have vs:vertices.eval z=v:=rfl
  have av:(countCells wordWidth vertices countT).eval z=A:=by rw [countCells,Term.times_value,section_value,ns,vs,qs]
  have wv:(recordSize wordWidth vertices countT).eval z=W:=by rw [section_value,ns,vs,qs]
  have lim:U=Q+L+n+v+(B+1):=reader_bound ..
  obtain ⟨kept,ranks⟩:=indexed wordWidth vertices countT z (memory xs)
  have same:agree A mid (memory xs):=by simpa only [ns,vs,qs] using kept
  have scan:=rectangular_stream countT lenT wordWidth vertices z mid c U (by rw [qs];omega)
    (by rw [ns];omega) (by rw [ls];omega) (by simpa only [av,ns,vs,qs] using same)
    (by simpa only [av,wv,ns,vs,qs] using ranks)
  rw [qs,ls,ns,vs] at scan
  have fits:∀i:Fin 3,(Term.var i).eval z≤U:=by
    intro i;fin_cases i
    · change B≤U;omega
    · change n≤U;omega
    · change v≤U;omega
  have frame:=NativeGraphFrame.framed (by decide:3≤252) (fun i=>(.var i:Term 3)) (rectangle countT lenT wordWidth vertices) z mid (readerTop.eval z) U fits
  change text_ U mid (readerTop.eval z) (rectangle countT lenT wordWidth vertices) z=squareWords (NativeD2ReplySource.count B) (length B v) n (cleaned v c) at scan
  rw [scan,rectangular_payload] at frame
  exact frame

theorem rectangle_file:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun z=>C*(z+1)^e) ∧
    ∀(B n v:ℕ) (c:ℕ→ℕ→ℕ),f (replySource B n v c)=NativeD2ReplyInteger.source B n v (cleaned v c):=by
  obtain ⟨D,o,f,C,e,run_,write⟩:=physical (by decide:3≤252) readerPre readerPlan readerBound readerTop
  refine ⟨D,o,f,C,e,run_,?_⟩;intro B n v c
  have delivered:=write (parameters B n v) (gathered n v c (NativeD2ReplySource.count B)) (by rw [reader_bound];omega)
  have bits:=delivered.trans (reader_value B n v c)
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word bits).trans (Fields.word_bits _))

end Paper7.CircuitBlocks.Boundary.Monomial.Batch
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.rectangle_file

