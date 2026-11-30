import Paper7.CircuitBlocksCountDevice
import Paper7.CircuitBlocksLocalScalarFamily

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open NativeBinary CircuitLanguages.Preparation WordSimulation.MultiTape CounterCode.Stmt.Emitter
open QuadraticVerifier.RankReduction.Physical

def CountDevice.Output (P:CountDevice) (F:Family n) (s:FamilyFile.Selection n) (v:Fin n→ℕ) (input_:List Bool) (t width:ℕ) (out:List Bool):Prop:=
  Socket.File F s P.port P.bit P.machine (P.boot input_) v t width out

theorem CountDevice.output_wider (P:CountDevice) (F:Family n) (s:FamilyFile.Selection n) (v:Fin n→ℕ) (input_:List Bool)
    (t w W:ℕ) (xs:List Bool) (wide:w≤W) (h:P.Output F s v input_ t w xs):P.Output F s v input_ t W xs:=by
  obtain ⟨bounds,rest⟩:=h;refine ⟨?_,rest⟩;intro z hz i
  have span:=bounds z hz i;exact ⟨by omega,by omega⟩

theorem CountDevice.apply_file (P:CountDevice) (F:Family n) (s:FamilyFile.Selection n):
    ∃K e:ℕ,∀(v:Fin n→ℕ) (N:ℕ),(∀i,v i≤N)→∀(input_ xs:List Bool) (t W:ℕ),P.Returned input_ t W xs→
    ∃z,z≤t+1+K*(N+1)^e ∧ P.Output F s v input_ z (W+K*(N+1)^e) (FamilyFile.result F s v (memory xs)):=by
  obtain ⟨K,e,machine⟩:=FamilyFile.measured F s
  refine ⟨K,e,?_⟩;intro v N limit input_ xs t W counted
  obtain ⟨u,cost,val⟩:=machine v N limit (memory xs)
  obtain ⟨space,halt,pos,bytes⟩:=counted
  obtain ⟨z,work,done_⟩:=Socket.connect F s P.port P.bit P.machine (P.boot input_) v t W u (memory xs)
    (P.home input_) space halt pos bytes val
  exact ⟨z,by omega,P.output_wider F s v input_ z _ _ _ (by omega) done_⟩

def RingFile (P:CountDevice) (xs:List Bool) (p ell e t width n:ℕ):Prop:=
  P.Output Scalar.family Scalar.output ![p,ell,e] xs t width (Scalar.word p ell e n)

theorem CountDevice.ring_file (P:CountDevice):∃K d:ℕ,∀(p ell e L x:ℕ),x<2^L→∀N:ℕ,p≤N→ell≤N→e≤N→
    ∀(input_:List Bool) (t width:ℕ),P.Returned input_ t width (BitStream.low L x [])→
    ∃z,z≤t+1+K*(N+1)^d ∧ RingFile P input_ p ell e z (width+K*(N+1)^d) x:=by
  obtain ⟨K,d,call_⟩:=P.apply_file Scalar.family Scalar.output
  refine ⟨K,d,?_⟩;intro p ell e L x fit N hp hl he input_ t width h
  let v:Fin 3→ℕ:=![p,ell,e]
  have cap:∀i,v i≤N:=by intro i;fin_cases i <;>first | exact hp | exact hl | exact he
  obtain ⟨z,cost,file⟩:=call_ v N cap input_ _ t width h
  have value:FamilyFile.result Scalar.family Scalar.output v (memory (BitStream.low L x []))=Scalar.word p ell e x:=Scalar.value p ell e L x fit
  rw [value] at file;exact ⟨z,cost,file⟩

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.CountDevice.apply_file
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.CountDevice.ring_file

