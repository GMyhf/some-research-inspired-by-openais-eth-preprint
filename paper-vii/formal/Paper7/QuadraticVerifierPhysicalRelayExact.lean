import Paper7.QuadraticVerifierPhysicalRelayBounded
import Paper7.QuadraticVerifierPhysicalRelayPrinter

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Relay
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages CircuitLanguages.Preparation

theorem printer_home (F : Family k) (s : FamilyFile.Selection k) (v : Fin k→ℕ) (m : ℤ→Bool) (i):
    (FamilyFile.boot F s v m).head i=0:=by
  let P:=FamilyFile.text F s;let o:=FamilyFile.track F s;let j:=(TrackPairs.coordinates i).1
  change (if j=o then 0 else (FamilyDecision.boot P v m).head (TrackPairs.coordinates j).1)=0
  rw [FamilyDecision.seed_heads];simp

def sourceMachine:Producer where
  q:=_
  k:=_
  M:=device
  start n qs:=seed n qs.length (NativeBinary.memory (raw qs))
  out:=port
  home n qs i:=printer_home program outputs (parameters n qs.length) (NativeBinary.memory (raw qs)) i
  generated:=original

def fieldOutput:Output:=⟨fun n r=>Walsh.Stream.acc n r+r,fun n _=>n+1,fun n _ b=>BitStream.low (n+1) b []⟩

def solver:=Chain.machine Walsh.Stream.routine device port
def boot (qs : List (Poly n)):=Chain.boot Walsh.Stream.routine port (seed n qs.length (NativeBinary.memory (raw qs)))
def answerPort:=Chain.output Walsh.Stream.routine sourceMachine.k

theorem counted:Counted sourceMachine Walsh.Stream.routine fieldOutput:=
  compute sourceMachine Walsh.Stream.routine fieldOutput Walsh.Stream.exact

end Paper7.QuadraticVerifier.RankReduction.Physical.Relay
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Relay.counted

