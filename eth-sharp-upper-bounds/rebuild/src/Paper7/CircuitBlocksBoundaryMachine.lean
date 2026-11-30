import Paper7.CircuitBlocksBoundaryPrepared

namespace Paper7.CircuitBlocks.Boundary.Emit
open Source SharedCircuit TruthCNF CircuitEncoding NativeBinary
open NativePhysicalSlots.Stream NativePhysicalSlots.File PermissionExposedPublicPowers
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def values (N w g b B:ℕ):Fin 5→ℕ:=![N,w,g,b,B]
def args : Bank (Term 5):=arrangement (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
def work:Family 5:=prepare (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
def framed (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g) (Y X:Fin (wires O p*2)→Bool):Input:=
  let xs:=input O p o Y X
  RawFamily.binarySource (by decide:5≤252) (values xs.length w g b (Code.width w g)) xs

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun n=>C*(n+1)^e) ∧
    ∀{w g b:ℕ} (O:Owners w g b) (p:Program (Gate (Fin w)) g) (o:Fin g) (Y X:Fin (wires O p*2)→Bool),
      b≤2^Code.width w g→f (framed O p o Y X)=Fields.word (Source.file O p Y X):=by
  obtain ⟨D,o,f,C,e,run_,write⟩:=physical (by decide:5≤252) work (display args) (succT args.limit) (top args.powers args.limit)
  refine ⟨D,o,f,C,e,run_,?_⟩;intro w g b O p out Y X fit
  let xs:=input O p out Y X;let v:=values xs.length w g b (Code.width w g)
  have ok:=prepared (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) v O p out Y X rfl rfl rfl rfl fit le_rfl
  have file_:=displayed args v _ _ _ O p Y X ok
  have actual:=write v xs (show 0<args.limit.eval v+1 from Nat.zero_lt_succ _)
  change f (RawFamily.binarySource _ v xs)=Fields.word _
  rw [←Fields.word_bits (f _)];exact congrArg Fields.word (actual.trans file_)

end Paper7.CircuitBlocks.Boundary.Emit
#print axioms Paper7.CircuitBlocks.Boundary.Emit.ordinary

