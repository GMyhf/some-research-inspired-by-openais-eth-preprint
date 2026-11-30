import NativeRankIngress
import NativeUnrankLoop

/-! Correctly sized raw compact port bits into exact checked decoder.
Actual layout is responsible for the raw span width, as in SourcePortOrder.
The input includes an explicit Pascal bank, never an answer per rank. -/
noncomputable section
namespace SharpETH.Compact.NativeBlockDecode
open Paper7 NativeDfsControl.Files NativeBinary FinitePrecision

structure Job where
  N : Nat
  d : Nat
  raw : List Bool
  hd : d≤N
  width : raw.length = Nat.clog 2 (N.choose d)

def Job.size (j : Job) : j.raw.length≤j.N+1 := by
  rw [j.width]
  exact (NativeRankIngress.clog_le ..).trans (Nat.le_succ _)

def Job.loop (j : Job) : NativeUnrankLoop.Job :=
  ⟨j.N,j.d,(lowNum j.raw : Nat),j.hd⟩

def Job.source (j : Job) : List Bool :=
  pair (tally (j.N+1)) (pair (PascalFrame.bank j.N) (pair (tally j.d) j.raw))

def Job.answer (j : Job) : List Bool :=
  match ChoiceWord.decodePorts j.N j.d j.raw with
  | some w => true::w.bits
  | none => [false]

theorem decoded : Computes Job.source Job.answer := by
  let src := copy Job.source
  have P : Prints Job.source (fun j=>tally (j.N+1)) := src.first
  have B : Prints Job.source (fun j=>PascalFrame.bank j.N) := src.second.first
  have D : Prints Job.source (fun j=>tally j.d) := src.second.second.first
  have R : Prints Job.source Job.raw := src.second.second.second
  have pad := NativeRankIngress.pad_printed P R Job.size
  have start : Prints Job.source (fun j=>j.loop.source) := P.both (B.both (D.both pad))
  apply (start.computes.then_ (NativeUnrankLoop.decoded.reindex Job.loop)).congr
  intro j
  change j.loop.answer = _
  unfold Job.answer NativeUnrankLoop.Job.answer ChoiceWord.decodePorts
  simp only [binomial_eq_choose,j.width,if_true,ChoiceWord.fast_same,Job.loop,
    NativeRankIngress.widened_value _ _ j.size]
  cases ChoiceWord.unrank j.N j.d (lowNum j.raw) <;> rfl

#print axioms decoded
end SharpETH.Compact.NativeBlockDecode
