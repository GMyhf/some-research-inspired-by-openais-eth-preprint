import Paper7.QuantumKernelPacket
import Paper7.QuantumKernelLayout
import Paper7.QuantumDoubledWords

/-! The emitted packet names its physical arithmetic operation and
contains all operand coordinates, including the zeros of unused words. -/
noncomputable section
namespace Paper7.QuantumKernelPacked
open QuantumCyclotomic QuantumDoubled QuantumKernelPacket QuantumLocalArithmetic QuantumKernelBits QuantumKernelLayout
open NativePhysicalSlots.Stream WordSimulation.MultiTape CounterCode.Stmt.Emitter
def normal (w:ℕ) (bra:Bool) (a:QuantumCyclotomic.Word):Data:=⟨w,false,bra,a,zero⟩
def squaredSum (w:ℕ) (a b:QuantumCyclotomic.Word):Data:=⟨w,true,false,a,b⟩
def oriented_ (w:Term k) (bra:Bool) (p:Plan k):Plan k:=envelope false bra p (canonical false w)
def squaring (p q:Plan k):Plan k:=envelope true false p q
theorem normal_ (w:Term k) (bra:Bool) (p:Plan k) (m:ℤ→Bool) (C U:ℕ) (v:Fin k→ℕ) (a:QuantumCyclotomic.Word)
    (fee:w.eval v≤U) (arg:text_ U m C p v=words (w.eval v) a):
    text_ U m C (oriented_ w bra p) v=(normal (w.eval v) bra a).packet:=by
  rw [oriented_,emitted,arg,canonical_ _ _ _ _ _ _ fee];rfl
theorem sum_ (w:Term k) (p q:Plan k) (m:ℤ→Bool) (C U:ℕ) (v:Fin k→ℕ) (a b:QuantumCyclotomic.Word)
    (first:text_ U m C p v=words (w.eval v) a) (second:text_ U m C q v=words (w.eval v) b):
    text_ U m C (squaring p q) v=(squaredSum (w.eval v) a b).packet:=by
  rw [squaring,emitted,first,second];rfl
theorem value_normal (w:ℕ) (b:Bool) (a:QuantumCyclotomic.Word):(normal w b a).value=oriented b a:=by cases b <;>rfl
theorem value_squared (w:ℕ) (a b:QuantumCyclotomic.Word):(squaredSum w a b).value=add (squared a) (squared b):=rfl
end Paper7.QuantumKernelPacked
end
