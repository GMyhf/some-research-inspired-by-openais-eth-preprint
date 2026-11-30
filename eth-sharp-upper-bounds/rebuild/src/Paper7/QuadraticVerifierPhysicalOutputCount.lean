import Paper7.QuadraticVerifierPhysicalOutputFinish
import Paper7.QuadraticVerifierPhysicalRelayBounded

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Exported
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter NativeBinary

def routine:Family 2:=pass dimT rowT
def spec:Relay.Output:=⟨fun _ _=>1,fun n _=>(n+1)+1+(n+1),fun n _ b=>word (BitStream.low (n+1) b [])⟩

theorem iterated (qs : List (Poly n)) (j : ℕ) (small:j<2^qs.length):
    Stream.State (Replay.iterateRows (routine.rows (parameters n qs.length)) (Stream.memory qs) j) qs j:=by
  induction j with
  | zero=>exact Stream.initial qs
  | succ j ih=>exact (nextPass dimT rowT (parameters n qs.length) qs _ j rfl rfl small (ih (by omega))).1

theorem before (qs : List (Poly n)) (j : ℕ) (small:j+1<2^qs.length):
    Replay.iterateRows (routine.rows (parameters n qs.length)) (Stream.memory qs) (j+1) 0=false:=
  (nextPass dimT rowT (parameters n qs.length) qs _ j rfl rfl small (iterated qs j (by omega))).2

theorem final_ (qs : List (Poly n)) (j : ℕ) (last:j+1=2^qs.length):
    let m:=Replay.iterateRows (routine.rows (parameters n qs.length)) (Stream.memory qs) (j+1);let w:=n+1
    m 0=true ∧ view m 1 (w+1+w)=word (BitStream.low w (zeros qs.get).card []):=
  lastPass dimT rowT (parameters n qs.length) qs _ j rfl rfl last (iterated qs j (by omega))

theorem solves:Relay.Solves routine spec:=by
  obtain ⟨C,e,machine⟩:=Replay.uniform routine
  refine ⟨2*C,e,?_⟩;intro n qs
  let r:=qs.length;let N:=2^r;let v:=parameters n r;let p:=N-1;let cost:=C*(n+r+1)^e
  have nonempty:0<N:=pow_pos (by decide) _
  have last:p+1=N:=by dsimp [p];omega
  have more:∀i<p,Replay.iterateRows (routine.rows v) (Stream.memory qs) (i+1) 0=false:=by
    intro i hi;apply before qs i;change i+1<N;omega
  have answer:=final_ qs p last
  obtain ⟨t,fee,ram⟩:=machine v (n+r) (by intro i;unfold v parameters;split <;>omega) p (Stream.memory qs) (Stream.clear_flag qs) more answer.1
  have checked:=Stream.from_replay routine v (Stream.memory qs) t cost _ _ _ _ ram answer.2
  have enlarged:2*cost=(2*C)*(n+r+1)^e:=by dsimp [cost];ring
  have clock:t≤N*(2*cost):=by
    change t≤(p+2)*cost at fee
    calc
      t≤(p+2)*cost:=fee
      _≤(N*2)*cost:=Nat.mul_le_mul_right _ (by omega)
      _=N*(2*cost):=Nat.mul_assoc ..
  rw [enlarged] at clock
  exact ⟨t,clock,Stream.widen routine v (Stream.memory qs) t cost _ _ _ _ (by rw [←enlarged];omega) checked⟩

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Exported
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Exported.solves

