import Paper7.NativeArithmeticHandoffLayout
import Paper7.NativeArithmeticHandoffScanner
import Paper7.NativeFamilySeed

namespace Paper7.NativeArithmeticFile.Handoff
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter NativeBoolean

def sourceSize:=Transpose.wholeSize+1+1
def parameterPort : Fin 3→Fin sourceSize:=![Transpose.inputCountTape,Transpose.parameterTape .width,Transpose.parameterTape .gates]
def sourcePort : Fin 4→Fin sourceSize:=Fin.lastCases Transpose.outputTape parameterPort

theorem source_numbers (i : Fin 4) :
    (sourcePort i).val=(![Transpose.registers,1,6,Transpose.registers+4] : Fin 4→ℕ) i:=by
  fin_cases i <;> rfl
theorem source_distinct : Function.Injective sourcePort:=by
  intro i j eq;have h:=congrArg Fin.val eq
  simp only [source_numbers] at h
  have ten : 10≤Transpose.registers:=by unfold Transpose.registers;omega
  fin_cases i <;> fin_cases j <;> first | rfl | change _ at h;dsimp at h;omega

def sourcePorts : MultiTape.Placement.Layout 4 sourceSize:=CircuitLanguages.Preparation.injectLayout sourcePort source_distinct
def targetSize (F : Family 3):=3+F.recordPrinter.scratch+5
def parameterSlot (F : Family 3) (i : Fin 3) : Fin (targetSize F):=⟨i.val,by have:=i.isLt;unfold targetSize;omega⟩
def dataSlot (F : Family 3):=(RecordSource.Physical.Producer.rear (3+F.recordPrinter.scratch)).slot 3
def targetPort (F : Family 3) : Fin 4→Fin (targetSize F):=Fin.lastCases (dataSlot F) (parameterSlot F)
theorem data_val (F : Family 3) : (dataSlot F).val=3+F.recordPrinter.scratch+3:=rfl
theorem target_numbers (F : Family 3) (i : Fin 4) :
    (targetPort F i).val=(![0,1,2,3+F.recordPrinter.scratch+3] : Fin 4→ℕ) i:=by
  fin_cases i <;> rfl
theorem target_distinct (F : Family 3) : Function.Injective (targetPort F):=by
  intro i j eq;have h:=congrArg Fin.val eq;simp only [target_numbers] at h
  fin_cases i <;> fin_cases j <;> first | rfl | dsimp at h;omega

def targetPorts (F : Family 3) : MultiTape.Placement.Layout 4 (targetSize F):=CircuitLanguages.Preparation.injectLayout _ (target_distinct F)
def sourceLayout (F : Family 3):=Layout.source sourcePorts (targetSize F)
def adapterLayout (F : Family 3):=Layout.top sourceSize (targetSize F)
def targetLayout (F : Family 3):=Layout.target (targetPorts F) sourceSize
def low7 : MultiTape.Placement.Layout 7 9:=.prefix (by decide)
def low8 : MultiTape.Placement.Layout 8 9:=.prefix (by decide)
def all9:=MultiTape.Placement.Layout.refl 9
def values (D : Description) : Fin 3→ℕ:=![D.inputs,D.precision,D.body.length]

theorem source_parameter (F : Family 3) (i : Fin 3) :
    (sourceLayout F).slot (parameterPort i)=(adapterLayout F).slot (slot i):=by
  have h:=Layout.source_at sourcePorts (targetSize F) i.castSucc
  simpa only [sourcePorts,CircuitLanguages.Preparation.injectLayout,sourcePort,Fin.lastCases_castSucc,Layout.shared,Layout.common] using h
theorem source_output (F : Family 3) : (sourceLayout F).slot Transpose.outputTape=(adapterLayout F).slot 4:=Layout.source_at sourcePorts _ (Fin.last 3)
theorem target_parameter (F : Family 3) (i : Fin 3) :
    (targetLayout F).slot (parameterSlot F i)=(adapterLayout F).slot (slot i):=by
  have h:=Layout.target_at (targetPorts F) sourceSize i.castSucc
  simpa only [targetPorts,CircuitLanguages.Preparation.injectLayout,targetPort,Fin.lastCases_castSucc,Layout.shared,Layout.common] using h
theorem target_data (F : Family 3) : (targetLayout F).slot (dataSlot F)=(adapterLayout F).slot 4:=Layout.target_at (targetPorts F) _ (Fin.last 3)

theorem numeric (D : Description) (i : Fin 3) : (Transpose.media D).head (parameterPort i)=((values D i):ℤ):=by
  fin_cases i
  · exact Transpose.count_head D
  · exact Transpose.end_head D .width
  · exact Transpose.end_head D .gates
theorem roots (D : Description) (i : Fin 3) (z : ℤ) (h : Fin 7) : (Transpose.media D).tape (parameterPort i) z h=decide (z=0):=by
  fin_cases i <;> apply Transpose.origin_data

end Paper7.NativeArithmeticFile.Handoff
#print axioms Paper7.NativeArithmeticFile.Handoff.numeric
