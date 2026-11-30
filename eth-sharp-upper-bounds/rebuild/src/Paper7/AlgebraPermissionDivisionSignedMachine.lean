import Paper7.AlgebraPermissionDivisionSignedRows
import Paper7.RawFamilyNativeMemory

/-! The exact signed-division step reads both signed operands from the
same finite parameter and payload file on an ordinary machine. -/
namespace Paper7.PermissionDivisionSignedMachine
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionDivisionSignedRows PermissionDivisionSign

theorem physical:∃C e:ℕ,∀(w:ℕ) (x y:ℤ),y≠0→y∣x→x.natAbs<2^w→y.natAbs<2^w→
    let f:=RawFamily.file (fun _:Fin 1=>w) (data_ w x y)
    ∃t,t≤C*(f.length+1)^e ∧
      let R:=WordSimulation.MultiTape.run (RawFamily.machine family (by decide)) (RawFamily.boot family (by decide) f) t
      let out:=fun z=>R.tape (RawFamily.memory family) z 0
      (∀j:ℕ,j<d w→ out j=memory (data_ w x y) j) ∧
        view out (result w) w=BitStream.low w (x/y).natAbs [] ∧ out (sign w)=neg (x/y) ∧
        view out (rest w) w=BitStream.low w 0 [] ∧
        (RawFamily.machine family (by decide)).table.get (WordSimulation.MultiTape.code (WordSimulation.MultiTape.read R))=none:=by
  obtain ⟨C,e,exec_⟩:=RawFamily.physical family (by decide)
  refine ⟨C,e,?_⟩;intro w x y nz div xb yb
  obtain ⟨t,ht,mem,stop⟩:=exec_ (fun _=>w) (data_ w x y)
  rw [RawFamily.native_memory,printed] at mem
  have val:=value w x y nz div xb yb
  refine ⟨t,ht,fun j hj=>(mem j).trans (val.1 j hj),?_,(mem _).trans val.2.2.1,?_,stop⟩
  · rw [funext mem];exact val.2.1
  · rw [funext mem];exact val.2.2.2

#print axioms physical
end Paper7.PermissionDivisionSignedMachine
