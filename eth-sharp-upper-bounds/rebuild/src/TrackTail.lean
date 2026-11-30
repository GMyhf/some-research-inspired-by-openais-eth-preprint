import TrackSum
import Paper7.NativeDfsFileTerms
import Paper7.NativeDfsFileSplit

namespace SharpETH.Compact.ActualTrack
open Paper7 NativeBinary PermissionCoordinateInput
open NativeDfsControl.Files WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure TailJob where
  p : Nat
  n : Nat
  k : Nat
  x : Nat → Coeff p

def TailJob.left (s : TailJob) := words s.p s.k s.x
def TailJob.suffix (s : TailJob) : SumJob := ⟨s.p,s.n,fun j=>s.x (s.k+j)⟩
def TailJob.file (s : TailJob) : W :=
  pair (tally s.p) (pair (tally s.k) (pair (tally s.n) (words s.p (s.k+s.n) s.x)))

private theorem word_concat (p k n : Nat) (x : Nat → Coeff p) :
    words p (k+n) x = words p k x ++ words p n (fun j=>x (k+j)) := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [Nat.add_succ]
    unfold words at *
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih]
    conv_rhs => rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    simp [List.append_assoc]

theorem prints_tail_sum :
    Prints TailJob.file (fun s=>encode s.p (partialAcc s.suffix.x s.n)) := by
  let read := copy TailJob.file
  have dim (i : Fin 2) : Prints TailJob.file
      (fun s=>tally ((![(s.p),(s.k)] : Fin 2 → Nat) i)) := by
    fin_cases i
    · exact read.first
    · exact read.second.first
  have span : Prints TailJob.file (fun s=>tally (s.k*s.p)) :=
    (term TailJob.file (by decide:2≤252) (fun s=>![s.p,s.k]) dim ((Term.var 1).times (Term.var 0))).congr
      (by intro s; rw [Term.times_value]; rfl)
  have original_ : Prints TailJob.file (fun s=>s.left++s.suffix.data) :=
    read.second.second.second.congr (fun s=>word_concat s.p s.k s.n s.x)
  have tail := ((span.both original_).then_ (splitAt_ TailJob.left
    (fun s=>s.suffix.data) (fun s=>tally (s.k*s.p)) (by intro s; simp [tally,TailJob.left,bytes]))).second
  have req : Prints TailJob.file (fun s=>s.suffix.file) :=
    read.first.both (read.second.second.first.both tail)
  exact req.then_ (prints_sum.reindex TailJob.suffix)

#print axioms prints_tail_sum
end SharpETH.Compact.ActualTrack
