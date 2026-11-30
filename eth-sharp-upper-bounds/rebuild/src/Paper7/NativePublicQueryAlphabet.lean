import Paper7.RawFamilyCapture
import Paper7.NativeArithmeticTransposeAlphabet

/-! A finite seven-track source alphabet permits every public parameter
of the original packet program to be measured on the same source tape.
The distinguished parameter token marks the public-prefix boundary. -/
namespace Paper7.NativeBoolean.ParameterStream
open WordSimulation.MultiTape CounterCode Stmt Emitter Streaming
open RawFamily (Token)

def encode (hk:k≤124):Option (Token k)→Fin 128
  | none=>0
  | some (.parameter i)=>⟨i.val+1,by have:=i.isLt;omega⟩
  | some (.payload false)=>⟨k+1,by omega⟩
  | some (.payload true)=>⟨k+2,by omega⟩
  | some .end_=>⟨k+3,by omega⟩
def decode (k:ℕ) (z:Fin 128):Option (Token k):=
  if h:0<z.val ∧ z.val≤k then some (.parameter ⟨z.val-1,by omega⟩)
  else if z.val=k+1 then some (.payload false)
  else if z.val=k+2 then some (.payload true)
  else if z.val=k+3 then some .end_ else none

theorem decoded (hk:k≤124) (x:Option (Token k)):decode k (encode hk x)=x:=by
  cases x with
  | none=>simp [decode,encode]
  | some t=>cases t with
    | parameter i=>
      have h:0 < i.val+1 ∧ i.val+1≤k:=by have:=i.isLt;omega
      simp [decode,encode,h]
    | payload b=>cases b <;>simp [decode,encode]
    | end_=>simp [decode,encode]

def alphabet (hk:k≤124):Alphabet (Option (Token k)) 7:=
  DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.number (encode hk) (decode k) (decoded hk)

theorem alphabet_blank (hk:k≤124):(alphabet hk).put none=fun _=>false:=by
  funext i
  change (BitVec.ofFin (0:Fin 128):BitVec 7).getLsbD i.val=false
  simp

#print axioms decoded
end Paper7.NativeBoolean.ParameterStream
