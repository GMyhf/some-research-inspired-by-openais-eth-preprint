import Paper7.NativeDfsPacketSumMachine

namespace Paper7.NativeDfsPacket.Iteration.Shape
open NativeBinary FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open QuadraticVerifier.RankReduction.Physical.Walsh QuadraticVerifier.RankReduction.Physical.Walsh.Replay
open scoped Polynomial BigOperators

theorem history (S:Shape k) (F:Family p) (args:Fin p→Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1) (nd:S.degree.eval v=n)
    (bs cs:List Bool) (lbs:bs.length=S.payload.eval v) (lcs:cs.length=S.common.eval v)
    (value:ℕ→AlgebraWord f (S.word.eval v) (S.ell.eval v))
    (actual:∀j<2^(S.guesses.eval v), rep f hm degree
      (rows 0 (NativeBinary.memory (cs++BitStream.low (S.guesses.eval v) j []++bs)) (F.rows (Family.Window.args args v))) (S.result.eval v) (value j)):
    let B:=S.body F args;let m:=NativeBinary.memory (false::bs++cs);let times:=2^(S.guesses.eval v)
    let bank:=iterateRows (B.rows v) m
    m 0=false ∧ (∀j<times,bank (j+1) 0=decide (j+1=times)) ∧
      rep f hm degree (bank times) (S.acc.eval v) (∑j∈Finset.range times,value j):=by
  let B:=S.body F args;let R:=S.guesses.eval v;let m:=NativeBinary.memory (false::bs++cs)
  let P:=fun t:ℕ=>∑j∈Finset.range t,value j
  let bank:=iterateRows (B.rows v) m
  have init:=initialized S v f hm degree bs cs lbs lcs
  have invariant (t:ℕ) (ht:t≤2^R):State S v f hm degree bs cs t (P t) (bank t):=by
    induction t with
    | zero=>simpa only [P,Finset.range_zero,Finset.sum_empty] using init.2
    | succ j ih=>
      have small:j<2^R:=ht
      have step_:=stepped S F args v f hm degree nd bs cs j (P j) (value j) (bank j) (ih small.le) small (actual j small)
      simpa only [P,Finset.sum_range_succ] using step_.2
  have flag (j:ℕ) (hj:j<2^R):bank (j+1) 0=decide (j+1=2^R):=
    (stepped S F args v f hm degree nd bs cs j (P j) (value j) (bank j) (invariant j hj.le) hj (actual j hj)).1
  exact ⟨init.1,flag,(invariant _ le_rfl).sum_⟩

end Paper7.NativeDfsPacket.Iteration.Shape
#print axioms Paper7.NativeDfsPacket.Iteration.Shape.history
