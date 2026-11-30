import TrackedLocalCall
import Paper7.NativeDfsArchiveAppend
import Paper7.NativeDfsComparedFields

namespace SharpETH.Compact.ActualTrack
open Paper7
open NativeDfsControl.Files

structure StampJob where
  Y : Nat
  y : Fin (Y+1)
  row : List Bool

def StampJob.input (a : StampJob) : List Bool :=
  pair (tally a.Y) (pair (tally a.y.val) a.row)
def StampJob.key (a : StampJob) : List Bool :=
  List.ofFn (TrackedLocalCall.key a.Y a.y.val)
def StampJob.output (a : StampJob) : List Bool :=
  NativeDfsControl.Archive.stamp a.key a.row

theorem prints_key : Prints StampJob.input StampJob.key := by
  let src := copy StampJob.input
  have Y := src.first.successor
  have y := src.second.first
  have restTally := (Y.both y).then_ (difference (fun a : StampJob => tally (a.Y+1))
    (fun a=>tally a.y.val))
  have zeros : Prints StampJob.input (fun a=>List.replicate (a.Y+1-a.y.val) false) := by
    apply (restTally.then_ (substitute _ (fun _=>[false]))).congr
    intro a
    simp [← List.map_eq_flatMap,tally]
  apply (y.append zeros).congr
  intro a
  exact (TrackedLocalCall.key_bytes a.Y a.y.val (by have := a.y.isLt; omega)).symm

/-- Correct archive ABI and genuinely charged cut-key repetition, after a
single tracked row has been computed. -/
theorem prints_stamp : Prints StampJob.input StampJob.output :=
  (prints_key.both (copy StampJob.input).second.second).then_
    (NativeDfsControl.Archive.annotated StampJob.key StampJob.row)

#print axioms prints_key
#print axioms prints_stamp
end SharpETH.Compact.ActualTrack
