import Paper7.NativeDfsPacketRound
import Paper7.QuadraticVerifierPhysicalReplayFamily

/-! All row choices share one real polynomial space bank. The code
is printed once. Each mask triggers one original finite-source
callee and adds the full growing coefficient array in place. -/
namespace Paper7.NativeDfsPacket.Iteration
open NativeBinary FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open QuadraticVerifier.RankReduction.Physical.Walsh QuadraticVerifier.RankReduction.Physical.Walsh.Replay
open scoped Polynomial BigOperators

namespace Shape
theorem initialized (S:Shape k) (v:Fin k→ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic)
    {n:ℕ} (degree:f.natDegree=n+1) (bs cs:List Bool) (lbs:bs.length=S.payload.eval v) (lcs:cs.length=S.common.eval v):
    let m:=NativeBinary.memory (false::bs++cs)
    m 0=false ∧ State S v f hm degree bs cs 0 0 m:=by
  let src:=false::bs++cs;let m:=NativeBinary.memory src
  obtain ⟨_,fr,ma,ac,_,_,_,_,_⟩:=values S v
  have len:src.length=S.mask.eval v:=by dsimp [src];rw [List.length_append,lbs,lcs,ma,fr];omega
  have out (i:ℕ) (hi:S.mask.eval v ≤ i):m i=false:=memory_blank src i (Or.inr (by rw [len];exact_mod_cast hi))
  have body:=view_split m 0 [false] (bs++cs) (memory_view src)
  obtain ⟨pay,com⟩:=view_split m 1 bs cs body.2
  have start:m 0=false:=by exact memory_at src ⟨0,by simp [src]⟩
  refine ⟨start,?_,?_,?_,?_⟩
  · simpa only [lbs] using pay
  · simpa only [fr,lbs,lcs] using com
  · apply (bit_view ..).mpr;intro i;rw [Nat.zero_testBit];apply out;omega
  · apply keep_word f hm degree 0 _ (NativeJetMask.false_memory f hm degree _ _ _)
    intro i hi _;exact out i ((Nat.le_add_right (S.mask.eval v) _).trans (ac.symm.le.trans hi))

theorem all (S:Shape k) (F:Family p) (args:Fin p→Term k):
    ∃C e:ℕ,∀(v:Fin k→ℕ) (N:ℕ), (∀i,v i≤N) →
    ∀(f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1),S.degree.eval v=n →
    ∀bs cs:List Bool,bs.length=S.payload.eval v→cs.length=S.common.eval v →
    ∀value:ℕ→AlgebraWord f (S.word.eval v) (S.ell.eval v),
    (∀j<2^(S.guesses.eval v), rep f hm degree
      (rows 0 (NativeBinary.memory (cs++BitStream.low (S.guesses.eval v) j []++bs)) (F.rows (Family.Window.args args v))) (S.result.eval v) (value j)) →
    let B:=S.body F args;let m:=NativeBinary.memory (false::bs++cs);let times:=2^(S.guesses.eval v)
    let out:=iterateRows (B.rows v) m times
    ∃t,t≤(times+1)*(C*(N+1)^e) ∧ Outcome B v m t (C*(N+1)^e) out ∧
      rep f hm degree out (S.acc.eval v) (∑j∈Finset.range times,value j):=by
  obtain ⟨C,e,physical⟩:=uniform (S.body F args)
  refine ⟨C,e,?_⟩;intro v N bounds f hm n degree nd bs cs lbs lcs value actual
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
  let last:=2^R-1
  have pc:0<2^R:=Nat.two_pow_pos _;have final_:last+1=2^R:=Nat.sub_add_cancel pc
  obtain ⟨t,cost,run_⟩:=physical v N bounds last m init.1
    (fun j hj=>by
      change bank (j+1) 0=false
      exact (flag j (by omega)).trans (decide_eq_false (by omega)))
    (by change bank (last+1) 0=true;exact (flag last (by omega)).trans (decide_eq_true final_))
  rw [final_] at run_
  exact ⟨t,cost.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ final_.le)),run_,(invariant _ le_rfl).sum_⟩

end Shape
end Paper7.NativeDfsPacket.Iteration
#print axioms Paper7.NativeDfsPacket.Iteration.Shape.all
