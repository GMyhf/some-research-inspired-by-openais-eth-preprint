import SharpFlowerQueueCodec

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

structure QueueBranchApply (k : ℕ) where
  queue : QueueCodec k
  pos : 0<queue.fuel
  left : Word
  right : Word
  left_fit : left.length=(2*queue.vars+1)^k
  right_fit : right.length=(2*queue.vars+1)^k

namespace QueueBranchApply
variable {k : ℕ}
def input (x : QueueBranchApply k) : Word :=
  pair (pair [true] (pair x.left x.right)) x.queue.source
def output (x : QueueBranchApply k) : Word :=
  false::pair x.queue.current.header (pair (tally (x.queue.pending+2))
    (pair (pair (childFrame (x.queue.fuel-1) x.left)
      (pair (childFrame (x.queue.fuel-1) x.right) x.queue.rest)) x.queue.done_))

/-- Apply a genuine positive source decision packet to the occupied
queue. Fuel is read from the original current frame and physically
decremented exactly once; both new frames carry it. -/
theorem actual_apply (k : ℕ) : Prints (input (k:=k)) output := by
  let s:=input (k:=k)
  have pkt : Prints s (fun x=>pair [true] (pair x.left x.right)) := fst_ _ _
  have raw : Prints s (fun x=>x.queue.source) := snd_ _ _
  have hdr : Prints s (fun x=>x.queue.current.header) := raw.first
  have pending : Prints s (fun x=>tally (x.queue.pending+1)) := raw.second.first
  have pile : Prints s (fun x=>pair (pair x.queue.current.frame x.queue.rest) x.queue.done_) :=
    raw.second.second
  have fuel : Prints s (fun x=>tally x.queue.fuel) := pile.first.first.first
  have less : Prints s (fun x=>tally (x.queue.fuel-1)) := by
    apply ((fuel.congr (fun x=>congrArg tally (show x.queue.fuel=x.queue.fuel-1+1 by have:=x.pos;omega))).then_
      (predecessor (fun x : QueueBranchApply k=>x.queue.fuel-1)))
  have pending' : Prints s (fun x=>tally (x.queue.pending+2)) := pending.successor
  exact (hdr.both (pending'.both (((less.both pkt.second.first).both
    ((less.both pkt.second.second).both pile.first.second)).both pile.second))).tag false
end QueueBranchApply

/-- A source-shaped leaf record with a serialized completed suffix. This
printer certifies one exact source transition, not that retaining the
full completed list satisfies the sharp outer space theorem. -/
structure QueueLeafApply (k : ℕ) where
  queue : QueueCodec k
  doneCount : ℕ
  doneRows : Word
  valid : queue.done_ = pair (tally doneCount) doneRows

namespace QueueLeafApply
variable {k : ℕ}
def input (x : QueueLeafApply k) : Word := pair (pair [false] []) x.queue.source
def output (x : QueueLeafApply k) : Word :=
  decide (x.queue.pending=0)::pair x.queue.current.header (pair (tally x.queue.pending)
    (pair x.queue.rest (pair (tally (x.doneCount+1)) (pair x.queue.bitmap x.doneRows))))

theorem actual_apply (k : ℕ) : Prints (input (k:=k)) output := by
  let s := input (k:=k)
  have raw : Prints s (fun x=>x.queue.source) := snd_ _ _
  have hdr : Prints s (fun x=>x.queue.current.header) := raw.first
  have pending : Prints s (fun x=>tally (x.queue.pending+1)) := raw.second.first
  have left := pending.then_ (predecessor (fun x : QueueLeafApply k=>x.queue.pending))
  have pile : Prints s (fun x=>pair (pair x.queue.current.frame x.queue.rest) x.queue.done_) :=
    raw.second.second
  have log : Prints s (fun x=>pair (tally x.doneCount) x.doneRows) := pile.second.congr QueueLeafApply.valid
  have bt : Prints s (fun x=>[decide (x.queue.pending=0)]) := by
    apply (left.ifEmpty (constant s [true]) (constant s [false])).congr
    intro x
    by_cases h:x.queue.pending=0 <;> simp [tally,h]
  exact bt.append (hdr.both (left.both (pile.first.second.both
    (log.first.successor.both (pile.first.first.second.both log.second)))))
end QueueLeafApply

#print axioms QueueBranchApply.actual_apply
#print axioms QueueLeafApply.actual_apply
end ETHSharpOuter.SparseDfs.Flower
