import Paper7.NativeDfsFileArguments
import Paper7.NativePhysicalStreamBytes
/-! A finite ordinary-machine program writes a fixed-width unsigned
MSB-first identifier from the two measured unary values. Its running
time depends polynomially on these two input lengths. -/
namespace Paper7.NativeDfsControl.Files
open NativePhysicalSlots.Stream NativePhysicalSlots.File NativeBinary PermissionExposedPublicPowers CircuitEncoding.Code
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def numericBound:Term 2:=((Term.var 0).plus (.var 1)).plus (.constant 1)

theorem binaryId {α:Type u} (s:α→Word) (B n:α→ℕ)
    (width:Prints s (fun z=>tally (B z))) (value:Prints s (fun z=>tally (n z))) (fits:∀z,n z<2^(B z)):
    Prints s (fun z=>field (B z) (n z)):=by
  let v:=fun z=>![B z,n z]
  have fields (j:Fin 2):Prints s (fun z=>tally (v z j)):=by fin_cases j;exact width;exact value
  let hk:2≤252:=by decide
  have src:=Files.frame s hk v (fun _=>[]) fields (constant _ [])
  let b:Term 2:=.constant 0
  obtain ⟨D,o,F,A,e,clk,printed⟩:=physical hk (family b numericBound) (word b numericBound (.var 0) (.var 1)) numericBound (top b numericBound)
  apply src.raw clk;intro z
  let t:=v z;let m:=rows 0 (memory []) ((family b numericBound).rows t)
  let U:=numericBound.eval t
  have lim:U=B z+n z+1:=rfl
  have grid:=power_grid b numericBound t (memory [])
  have done_:=printed t [] (show 0<U by omega)
  apply done_.trans
  apply word_ b numericBound (.var 0) (.var 1) U t m ((top b numericBound).eval t) grid.1
  · change B z≤U;omega
  · change B z≤U;omega
  · change n z≤U;omega
  · exact fits z
end Paper7.NativeDfsControl.Files
#print axioms Paper7.NativeDfsControl.Files.binaryId
