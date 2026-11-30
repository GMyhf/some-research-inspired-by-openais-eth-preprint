import Paper7.NativeArithmeticTransposeJoint
import Paper7.NativeArithmeticTransposeAlphabet

/-! A fixed ordinary machine transposes the original seven-track
arithmetic package from zero heads and blank work tapes. Its output
file and five public parameter heads are available at the same halt. -/
namespace Paper7.NativeArithmeticFile.Transpose
open WordSimulation WordSimulation.MultiTape CounterCode Stmt Call Emitter NativeBoolean

def machine:=Fold.Replay.device (controlBits firstPass) (controlBits secondPass) alphabet physicalBit false firstPass secondPass
def boot (xs : List Symbol):=Fold.Replay.start (controlBits firstPass) (controlBits secondPass) wholeSize alphabet xs
def cell (i : Fin wholeSize):=i.castSucc.castSucc
def parameterTape (k : Key):=cell (parent 2 (key k))
def inputCountTape:=cell (child registers (0:Fin 2))
def outputTape:=Fin.last (wholeSize+1)

theorem parameterValue (D : Description) (k : Key) :
    (resultStore D).reg (parent 2 (key k))=k.get (finalData D):=by
  unfold resultStore Fold.Product.bank;rw [at_parent];exact key_value ..
theorem sizeValue (D : Description) : (resultStore D).reg (child registers (0:Fin 2))=D.inputs:=by
  unfold resultStore Fold.Product.bank;rw [at_child];rfl

theorem initial_heads (xs : List Symbol) : (boot xs).head=fun _=>0:=rfl
theorem source_track (D : Description) (z : ℤ) :
    (boot D.write).tape (Fold.Replay.focus wholeSize) z=digits (Streaming.sym .blank D.write z):=by
  rw [←original_tracks]
  simp [boot,Fold.Replay.start,Sequential.leftState,Fold.Replay.raw,Fold.Replay.media,Fold.Replay.focus]
theorem blank_work (xs : List Symbol) (j : Fin wholeSize) (z : ℤ) : (boot xs).tape (cell j) z=fun _=>false:=by
  simp [boot,Fold.Replay.start,Sequential.leftState,Fold.Replay.raw,Fold.Replay.media,cell]
theorem blank_output (xs : List Symbol) (z : ℤ) : (boot xs).tape outputTape z=fun _=>false:=by
  simp [boot,Fold.Replay.start,Sequential.leftState,Fold.Replay.raw,Fold.Replay.media,outputTape]

def sumFee : List Form→Fee | []=>.fixed 0 | f::fs=>.add (render f).fee (sumFee fs)
theorem summed (fs : List Form) (N : ℕ) :
    (sumFee fs).eval N=(fs.map (fun f=>(render f).fee.eval N)).sum:=by
  induction fs with | nil=>rfl | cons x xs ih=>simp only [sumFee,Fee.eval,List.map_cons,List.sum_cons,ih]

def rowFee : Fee:=.add (.add (sumFee forms) (.mul (.fixed 6) .input)) (.fixed 24)
def magnify : Fee:=.mul (.fixed 20) (.add .input (.fixed 1))
def clock : Fee:=.add (.add (.add (.mul .input (.fixed 67)) .input) (.mul .input (.add (magnify.subst rowFee) (.fixed 2)))) (.fixed 6)
theorem clock_value (D : Description) :
    clock.eval D.write.length=D.write.length*67+D.write.length+D.write.length*(budget (radius D)+2)+6:=by
  simp only [clock,Fee.eval,Fee.eval_subst,magnify,rowFee,summed,radius,budget,priceList]

theorem store_position (D : Description) (i : Fin wholeSize) :
    (Fold.Replay.snapshot (controlBits secondPass) alphabet physicalBit false secondPass D.write D.write.length (resultStore D)).head (cell i)=((resultStore D).reg i:ℤ):=by
  simp [Fold.Replay.snapshot,Fold.frame,Cursors.frame,Fold.state,Store.atPC,cell]

theorem uniform : ∃C d : ℕ,∀D : Description,∃t,t≤C*(D.write.length+1)^d ∧
    let R:=MultiTape.run machine (boot D.write) t
    R.head inputCountTape=D.inputs ∧ R.head (parameterTape .width)=D.precision ∧
    R.head (parameterTape .gates)=D.body.length ∧ R.head (parameterTape .base)=18*(D.inputs+1) ∧
    R.head (parameterTape .capacity)=18*(D.inputs+1)+D.body.length ∧
    R.head outputTape=(served D).length ∧ (∀z,R.tape outputTape z=physicalBit (Streaming.sym false (served D) z)) ∧
    machine.table.get (code (read R))=none:=by
  obtain ⟨C,d,polynomial⟩:=clock.polynomial;refine ⟨C,d,?_⟩;intro D
  obtain ⟨⟨n,hn,one⟩,⟨m,hm,two⟩⟩:=passes D
  obtain ⟨t,ht,heads,data,stop⟩:=Fold.Replay.physical (controlBits firstPass) (controlBits secondPass) alphabet physicalBit false bit_blank
    firstPass secondPass (control_fits _) (control_fits _) D.write one two
  have cost : t≤clock.eval D.write.length:=by rw [clock_value];omega
  let Q:=Fold.Replay.snapshot (controlBits secondPass) alphabet physicalBit false secondPass D.write D.write.length (resultStore D)
  change (MultiTape.run machine (boot D.write) t).head=Q.head at heads
  change (MultiTape.run machine (boot D.write) t).tape=Q.tape at data
  have nHead : Q.head inputCountTape=(D.inputs:ℤ):=
    (store_position D _).trans (congrArg (fun n : ℕ=>(n:ℤ)) (sizeValue D))
  have parameter (k : Key) : Q.head (parameterTape k)=(k.get (finalData D):ℤ):=
    (store_position D _).trans (congrArg (fun n : ℕ=>(n:ℤ)) (parameterValue D k))
  refine ⟨t,cost.trans (polynomial _),?_,?_,?_,?_,?_,?_,?_,stop⟩
  · rw [heads,nHead]
  · rw [heads,parameter];rfl
  · rw [heads,parameter];rfl
  · rw [heads,parameter];simp [finalData,state,Key.get]
  · rw [heads,parameter];simp [finalData,state,Key.get]
  · rw [heads];simp [Q,outputTape,Fold.Replay.snapshot,Fold.frame,Cursors.frame,Fold.state,Store.atPC];rfl
  · intro z;rw [data]
    simp [Q,outputTape,Fold.Replay.snapshot,Fold.frame,Cursors.frame,Fold.driver,Fold.compiler,Fold.state,Store.atPC];rfl

end Paper7.NativeArithmeticFile.Transpose
#print axioms Paper7.NativeArithmeticFile.Transpose.uniform
