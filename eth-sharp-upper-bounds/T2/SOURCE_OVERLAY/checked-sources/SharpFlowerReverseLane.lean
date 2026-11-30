import SharpFlowerFullBitmap

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (choose takeBit)

structure ReverseLane (k : ℕ) where
  code : HeartRequest
  valid : code.code<(code.slots+1)^k
  lane : Bool
  rest : Word
  acc : List (Finset (Fin code.slots))

namespace ReverseLane
variable {k : ℕ}
def input (x : ReverseLane k) : Word :=
  false::pair x.code.input (pair (x.lane::x.rest) (records x.acc))
def output (x : ReverseLane k) : Word :=
  x.rest.isEmpty::pair (pair (tally (x.code.code+1)) (tally x.code.slots))
    (pair x.rest (records (if x.lane then x.acc++[heart k x.code] else x.acc)))

/-- Consume one actual bitmap bit. False emits no record; true emits its
decoded occupied mask, including repeated aliases and zero-slot masks.
A later exact dedup normalizer is required to canonicalize raw records. -/
theorem actual_step (k : ℕ) : Prints (input (k:=k)) output := by
  let s:=input (k:=k)
  have q : Prints s (fun x=>pair x.code.input (pair (x.lane::x.rest) (records x.acc))) := dropOne _ _
  have bit : Prints s (fun x=>[x.lane]) := q.second.first.then_ (takeBit _ _)
  have remain : Prints s (fun x=>x.rest) := q.second.first.then_ (dropOne _ _)
  have acc := q.second.second
  have val := q.first.then_ ((actual_heart_mask k).reindex ReverseLane.code)
  have new_ : Prints s (fun x=>records (if x.lane then x.acc++[heart k x.code] else x.acc)) := by
    apply (choose bit (acc.append (val.both (constant s []))) acc).congr
    intro x
    cases x.lane <;> simp [records_append,records]
  have stop : Prints s (fun x=>[x.rest.isEmpty]) := by
    apply (remain.ifEmpty (constant s [true]) (constant s [false])).congr
    intro x
    cases x.rest <;> rfl
  exact stop.append (((q.first.first.successor).both q.first.second).both (remain.both new_))

end ReverseLane
#print axioms ReverseLane.actual_step
end ETHSharpOuter.SparseDfs.Flower


