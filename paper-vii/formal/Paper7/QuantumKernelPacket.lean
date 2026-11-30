import Paper7.QuantumKernelFourWords
import Paper7.QuantumKernelRequest

/-! One ordinary arithmetic postprocessor reads its mode bits, width,
and the two genuine four-coordinate operands on the same source. -/
noncomputable section
namespace Paper7.QuantumKernelPacket
open QuantumCyclotomic QuantumLocalArithmetic QuantumKernelBits
open NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages
open NativePhysicalSlots.Stream WordSimulation.MultiTape CounterCode.Stmt.Emitter
structure Data where
  w:ℕ
  high:Bool
  low:Bool
  a:QuantumCyclotomic.Word
  b:QuantumCyclotomic.Word
def code (a b:Bool) (u:List Bool):=pair [a] (pair [b] u)
def Data.packet (d:Data):=code d.high d.low (raw d.w d.a d.b)
def Data.file (d:Data):=pair (tally d.w) d.packet
def mode (high low:Bool):Mode:=if high then (if low then .product else .quiet) else (if low then .bra else .ket)
def Data.value (d:Data):=outcome (mode d.high d.low) d.a d.b
theorem compute (m:Mode):Prints Data.file (fun d=>words d.w (outcome m d.a d.b)):=by
  let src:=copy Data.file
  let v:=fun (d:Data) (_:Fin 1)=>d.w
  have built:=frame Data.file (by decide:1≤252) v (fun d=>raw d.w d.a d.b) (fun _=>src.first) src.second.second.second
  obtain ⟨D,o,f,C,e,clk,res⟩:=QuantumLocalArithmetic.binary_file m
  exact built.raw clk (fun d=>res d.w d.a d.b)
theorem output:Prints Data.file (fun d=>words d.w d.value):=by
  let src:=copy Data.file
  have hi:Prints Data.file (fun d=>[d.high]):=src.second.first
  have lo:Prints Data.file (fun d=>[d.low]):=src.second.second.first
  exact (NativeDfsLeaf.MaskFile.choose hi
    (NativeDfsLeaf.MaskFile.choose lo (compute .product) (compute .quiet))
    (NativeDfsLeaf.MaskFile.choose lo (compute .bra) (compute .ket))).congr (fun d=>by cases h:d.high <;>cases g:d.low <;>simp [Data.value,mode,h,g])
def envelope (high low:Bool) (a b:Plan k):Plan k:=.seq (literal (code high low [])) (.seq a b)
theorem emitted (high low:Bool) (a b:Plan k) (U:ℕ) (m:ℤ→Bool) (C:ℕ) (v:Fin k→ℕ):
    text_ U m C (envelope high low a b) v=code high low (text_ U m C a v++text_ U m C b v):=by
  change text_ U m C (literal (code high low [])) v++(_++_)=_;rw [literal_]
  simp [code,Counter.Tagged.pairWord,Fields.unary]
#print axioms output
end Paper7.QuantumKernelPacket
end
