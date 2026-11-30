import Paper7.NativeDfsPacketDigits
import Paper7.NativeSourceTriple
import Paper7.NativeFamilyJetCall

/-! Each iteration preserves the public payload and the current mask.
It assembles one actual weight input, clears and calls the weight
machine, adds its entire returned ring word, and increments the mask. -/
namespace Paper7.NativeDfsPacket.Iteration
open NativeBinary NativeJetStore WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

structure Shape (k:ℕ) where
  common:Term k
  payload:Term k
  guesses:Term k
  word:Term k
  ell:Term k
  degree:Term k
  result:Term k

namespace Shape
def cell (S:Shape k):Term k:=sizeT S.word S.ell (S.degree.plus (.constant 1))
def first (_:Shape k):Term k:=.constant 1
def front (S:Shape k):Term k:=S.first.plus S.payload
def mask (S:Shape k):Term k:=S.front.plus S.common
def acc (S:Shape k):Term k:=S.mask.plus S.guesses
def item (S:Shape k):Term k:=S.acc.plus S.cell
def buffer (S:Shape k):Term k:=S.item.plus S.cell
def inputSize (S:Shape k):Term k:=(S.common.plus S.guesses).plus S.payload
def base (S:Shape k):Term k:=S.buffer.plus S.inputSize

def assemble (S:Shape k):Family k:=NativeSourceTriple.codeT S.common S.guesses S.payload S.front S.mask S.first S.buffer
def invoke (S:Shape k) (F:Family p) (args:Fin p→Term k):Family k:=
  NativeFamilyJetCall.code F args S.word S.ell S.degree S.inputSize S.buffer S.base S.result S.item
def add (S:Shape k):Family k:=linearT true S.word S.ell (S.degree.plus (.constant 1)) S.acc S.item S.acc S.buffer
def advance (S:Shape k):Family k:=QuadraticVerifier.RankReduction.Physical.Walsh.advanceMask S.guesses S.mask S.buffer
def body (S:Shape k) (F:Family p) (args:Fin p→Term k):Family k:=.seq S.assemble (.seq (S.invoke F args) (.seq S.add S.advance))

theorem values (S:Shape k) (v:Fin k→ℕ):
    let w:=S.word.eval v;let ell:=S.ell.eval v;let d:=S.degree.eval v
    S.first.eval v=1 ∧ S.front.eval v=1+S.payload.eval v ∧ S.mask.eval v=S.front.eval v+S.common.eval v ∧
    S.acc.eval v=S.mask.eval v+S.guesses.eval v ∧ S.cell.eval v=size w ell (d+1) ∧
    S.item.eval v=S.acc.eval v+S.cell.eval v ∧ S.buffer.eval v=S.item.eval v+S.cell.eval v ∧
    S.inputSize.eval v=S.common.eval v+S.guesses.eval v+S.payload.eval v ∧ S.base.eval v=S.buffer.eval v+S.inputSize.eval v:=by
  dsimp only
  refine ⟨rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl⟩
  simp only [cell,sizeT,Term.times_value,size];rfl

theorem assembled (S:Shape k) (v:Fin k→ℕ) (m:ℤ→Bool) (bs cs gs:List Bool)
    (pay:view m 1 (S.payload.eval v)=bs) (common:view m (S.front.eval v) (S.common.eval v)=cs)
    (mask_:view m (S.mask.eval v) (S.guesses.eval v)=gs):
    let out:=rows 0 m (S.assemble.rows v)
    (∀j:ℕ,j<S.buffer.eval v → out j=m j) ∧ view out (S.buffer.eval v) (S.inputSize.eval v)=cs++gs++bs:=by
  obtain ⟨f_,f,ma,ac,_,it,bf,len,_⟩:=values S v
  have run_:=NativeSourceTriple.value (S.common.eval v) (S.guesses.eval v) (S.payload.eval v)
    (S.front.eval v) (S.mask.eval v) (S.first.eval v) (S.buffer.eval v) m (by omega) (by omega) (by omega)
  rw [f_,pay,common,mask_] at run_
  simpa only [assemble,NativeSourceTriple.printed,len] using run_

end Shape
end Paper7.NativeDfsPacket.Iteration
#print axioms Paper7.NativeDfsPacket.Iteration.Shape.assembled
