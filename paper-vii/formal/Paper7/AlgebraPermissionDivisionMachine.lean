import Paper7.AlgebraPermissionDivisionPrinter
import Paper7.RawFamilyNativeMemory

/-! A single ordinary fixed machine divides two positive-width binary
words from the actual raw file. The quotient and the remainder are
available after the same real run. The runtime uses raw file length. -/
namespace Paper7.PermissionDivisionMachine
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionDivisionPrinter PermissionDivisionSweep
def family:Family 1:=emitter (.var 0) (.constant 0) (.var 0) ((Term.constant 2).times (.var 0))
def data_ (w x y:ℕ):List Bool:=BitStream.low w x []++BitStream.low w y []
def params (w:ℕ):Fin 1→ℕ:=fun _=>w

theorem actual (w:ℕ):family.rows (params w)=rows_ w 0 w (2*w):=by
  simp [family,printed,params,Term.eval,Term.times_value]

theorem source (w x y:ℕ):
    view (memory (data_ w x y)) 0 w=BitStream.low w x [] ∧
    view (memory (data_ w x y)) w w=BitStream.low w y []:=by
  have whole:=memory_view (data_ w x y)
  have part:=view_split _ 0 (BitStream.low w x []) (BitStream.low w y []) whole
  simpa [BitStream.low_length] using part

theorem physical:∃C e:ℕ,∀(w x y:ℕ),0<y→x<2^w→y<2^w→
    let v:=params w
    let f:=RawFamily.file v (data_ w x y)
    ∃t,t≤C*(f.length+1)^e ∧
      let R:=WordSimulation.MultiTape.run (RawFamily.machine family (by decide)) (RawFamily.boot family (by decide) f) t
      let out:=fun z=>R.tape (RawFamily.memory family) z 0
      (∀j:ℕ,j<2*w→ out j=memory (data_ w x y) j) ∧
        view out (qslot w (2*w) w) w=BitStream.low w (x/y) [] ∧
        view out (rslot w (2*w) w) w=BitStream.low w (x%y) [] ∧
        (RawFamily.machine family (by decide)).table.get (WordSimulation.MultiTape.code (WordSimulation.MultiTape.read R))=none:=by
  obtain ⟨C,e,exec_⟩:=RawFamily.physical family (by decide)
  refine ⟨C,e,?_⟩;intro w x y pos small den
  obtain ⟨t,ht,mem,stop⟩:=exec_ (params w) (data_ w x y)
  rw [RawFamily.native_memory,actual] at mem
  obtain ⟨av,bv⟩:=source w x y
  have val:=run_value w 0 w (2*w) x y (memory (data_ w x y)) pos small den (by omega) (by omega) av bv
  refine ⟨t,ht,fun j hj=>(mem j).trans (val.1 j hj),?_,?_,stop⟩
  · rw [funext mem];exact val.2.1
  · rw [funext mem];exact val.2.2

#print axioms physical
end Paper7.PermissionDivisionMachine
