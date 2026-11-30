import Paper7.QuadraticVerifierPhysicalStreamRound
import Paper7.QuadraticVerifierPhysicalStreamInput
import Paper7.QuadraticVerifierPhysicalReplayFamily

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Cuboid Interpreter

def routine:Family 2:=round dimT rowT

theorem iterated (qs : List (Poly n)) (j : ℕ) (small:j≤2^qs.length):
    State (Replay.iterateRows (routine.rows (parameters n qs.length)) (memory qs) j) qs j:=by
  induction j with
  | zero=>exact initial qs
  | succ j ih=>
    have h:j<2^qs.length:=by omega
    exact (transition dimT rowT (parameters n qs.length) _ qs j rfl rfl h (ih (by omega))).1

theorem flag (qs : List (Poly n)) (j : ℕ) (small:j<2^qs.length):
    Replay.iterateRows (routine.rows (parameters n qs.length)) (memory qs) (j+1) 0=decide (j+1=2^qs.length):=
  (transition dimT rowT (parameters n qs.length) _ qs j rfl rfl small (iterated qs j small.le)).2

/-- The output is the actual rounded-down binary field on the sole mutable
interpreter tape, with its real head at zero. -/
def CountRun (F : Family k) (v : Fin k→ℕ) (old : ℤ→Bool) (t space a len : ℕ) (answer : List Bool):Prop:=
  let M:=Replay.physical F.producer;let I:=Replay.boot (F.input v) old;let C:=run M I t
  let port:=(Replay.rear (k+F.recordPrinter.scratch)).slot 1
  Replay.Contained M I t space ∧ M.table.get (code (read C))=none ∧ C.head port=0 ∧
    NativeBinary.view (fun z=>C.tape port z 0) a len=answer

theorem from_replay (F : Family k) (v : Fin k→ℕ) (old : ℤ→Bool) (t space a len : ℕ) (m : ℤ→Bool) (b : List Bool)
    (actual:Replay.Outcome F v old t space m) (answer:NativeBinary.view m a len=b):CountRun F v old t space a len b:=by
  obtain ⟨budget,stop,home,bytes⟩:=actual
  exact ⟨budget,stop,home,(congrArg (fun M=>NativeBinary.view M a len) (funext bytes)).trans answer⟩

theorem widen (F : Family k) (v : Fin k→ℕ) (old : ℤ→Bool) (t small big a len : ℕ) (b : List Bool)
    (ok:small≤big) (run_:CountRun F v old t small a len b):CountRun F v old t big a len b:=by
  obtain ⟨space,rest⟩:=run_;refine ⟨?_,rest⟩
  intro z hz i;have h:=space z hz i;exact ⟨by omega,by omega⟩

theorem exact:∃K e : ℕ,∀(n : ℕ) (qs : List (Poly n)),∃t,t≤2^qs.length*(K*(n+qs.length+1)^e) ∧
    CountRun routine (parameters n qs.length) (memory qs) t (K*(n+qs.length+1)^e) (acc n qs.length+qs.length) (n+1)
      (BitStream.low (n+1) (zeros qs.get).card []):=by
  obtain ⟨C,e,machine⟩:=Replay.uniform routine
  refine ⟨2*C,e,?_⟩;intro n qs
  let r:=qs.length;let N:=2^r;let v:=parameters n r;let p:=N-1;let cost:=C*(n+r+1)^e
  have nonempty:0<N:=pow_pos (by decide) _
  have last:p+1=N:=by dsimp [p];omega
  have more:∀i<p,Replay.iterateRows (routine.rows v) (memory qs) (i+1) 0=false:=by
    intro i hi;have b:i<N:=by omega
    rw [flag qs i b];exact decide_eq_false (by change i+1≠N;omega)
  have stop:Replay.iterateRows (routine.rows v) (memory qs) (p+1) 0=true:=by
    rw [flag qs p (by change p<N;omega)]
    exact decide_eq_true last
  obtain ⟨t,fee,ram⟩:=machine v (n+r) (by intro i;unfold v parameters;split <;>omega) p (memory qs) (clear_flag qs) more stop
  have answer:=answer_bits qs _ (iterated qs N le_rfl)
  rw [last] at ram
  have checked:=from_replay routine v (memory qs) t cost _ _ _ _ ram answer
  have enlarged:2*cost=(2*C)*(n+r+1)^e:=by dsimp [cost];ring
  have clock:t≤N*(2*cost):=by
    change t≤(p+2)*cost at fee
    calc
      t≤(p+2)*cost:=fee
      _≤(N*2)*cost:=Nat.mul_le_mul_right _ (by omega)
      _=N*(2*cost):=Nat.mul_assoc .. 
  rw [enlarged] at clock
  exact ⟨t,clock,widen routine v (memory qs) t cost _ _ _ _ (by rw [←enlarged];omega) checked⟩

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Stream
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Stream.exact

