import Paper7.CircuitOracleThinCountProjection

/-! On each actual incoming packet extract its variable-length count
payload, compute w((m+2)^2) on the given ordinary width machine,
and retain the complete packet for the subsequent query writer. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.ThinCount
open Preparation ReductionLanguages WordSimulation.MultiTape

def probe (H : WidthMachine.Computes w) := Preparation.call (warm projection) (port 1) (ThinInput.evaluated H 0)
def probeOut (H : WidthMachine.Computes w) : Fin (probe H).k := Preparation.slot (port 1) (ThinInput.result H)
def tagged (H : WidthMachine.Computes w) := PairMedia.pack (probe H) (probeOut H)
def widthPort (H : WidthMachine.Computes w) : Fin (tagged H).k := PairMedia.port (probe H) (probeOut H)
def tagFee (H : WidthMachine.Computes w) (z p : ℕ) :=
  3*p+5+1+(3*z+8+1+ThinInput.time H 0 z)+1+PairMedia.fee (Fields.width (ThinInput.value w 0 z)) p

theorem both (H : WidthMachine.Computes w) (z tail : Word) :
    let x:=Fields.word (packetWord z tail)
    let y:=BinaryLength.natInput (ThinInput.value w 0 z.length)
    ∃t≤3*z.length+8+1+ThinInput.time H 0 z.length,let C:=run (probe H).machine ((probe H).initial x) t
      (probe H).stopped C ∧ C.head (probeOut H)=0 ∧ ∀j b,C.tape (probeOut H) j b=RawWriter.sourceCell y j b := by
  let x:=Fields.word (packetWord z tail)
  obtain ⟨t,le,ok,head,file⟩:=projection_real z tail
  obtain ⟨u,lu,done,origin,value⟩:=ThinInput.actual H 0 (Fields.word z)
  obtain ⟨v,lv,stop,view,_⟩:=postcall (warm projection) (ThinInput.evaluated H 0) (port 1) x (Fields.word z)
    t u ok head file done
  obtain ⟨rh,rt⟩:=view (ThinInput.result H)
  change u≤ThinInput.time H 0 z.length at lu
  exact ⟨v,by omega,stop,rh.trans origin,fun j b=>(congrArg (fun m=>m j b) rt).trans (value j b)⟩

set_option maxRecDepth 12000 in
theorem computed (H : WidthMachine.Computes w) (z tail : Word) :
    let x:=Fields.word (packetWord z tail)
    let v:=BinaryLength.digits (ThinInput.value w 0 z.length)
    ∃t≤tagFee H z.length x.1,let C:=run (tagged H).machine ((tagged H).initial x) t
      (tagged H).stopped C ∧ C.head (widthPort H)=0 ∧
      ∀j b,C.tape (widthPort H) j b=RawWriter.sourceCell (Fields.word (Tagged.pairWord v (packetWord z tail))) j b := by
  let x:=Fields.word (packetWord z tail)
  let y:=BinaryLength.natInput (ThinInput.value w 0 z.length)
  let D:=probe H
  let out:=probeOut H
  obtain ⟨t,lt,first,head,file,origHead,orig⟩:=duplicated x
  obtain ⟨s,ls,done,zero,value⟩:=both H z tail
  obtain ⟨u,lu,halt,right,left⟩:=postcall duplicate D copyPort x x t s first head
    (fun j b=>congrArg (fun m=>m j b) file) done
  obtain ⟨rightHead,rightTape⟩:=right out
  obtain ⟨leftHead,leftTape⟩:=left originalPort (by decide)
  obtain ⟨v,lv,stop,rh,rt⟩:=PairMedia.collected (withSource D) (Preparation.value D out) (Preparation.saved D) (Ne.symm (saved_ne D out))
    x y x u halt (rightHead.trans zero) (rightTape.trans (funext (fun j=>funext (value j)))) (leftHead.trans origHead) (leftTape.trans orig)
  have num : y.1=Fields.width (ThinInput.value w 0 z.length) := CircuitEncoding.Code.field_length ..
  rw [num] at lv
  refine ⟨v,by change v≤tagFee H z.length x.1;unfold tagFee;change t≤3*x.1+5 at lt;omega,stop,rh,?_⟩
  intro j b
  have same : Fields.bits y=BinaryLength.digits (ThinInput.value w 0 z.length) := Fields.bits_word _
  have raw : Fields.bits x=packetWord z tail := Fields.bits_word _
  rw [same,raw] at rt
  exact congrArg (fun m=>m j b) rt

end Paper7.CircuitLanguages.Relativized.Counter.ThinCount
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ThinCount.computed
