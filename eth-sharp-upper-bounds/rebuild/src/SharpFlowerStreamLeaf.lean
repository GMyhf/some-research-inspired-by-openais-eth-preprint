import SharpFlowerStreamFork

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open ETHSharpOuter.SparseDfs
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (mask)

structure StreamLeaf where
  header : Word
  fuel : ℕ
  bitmap : Word
  rest : Word
  addition : Addition

namespace StreamLeaf
def input (x : StreamLeaf) : Word :=
  false::stateFile x.header (pair (childFrame x.fuel x.bitmap) x.rest) (mask x.addition.width x.addition.old)
def event (x : StreamLeaf) : LeafEvent :=
  ⟨pair x.header x.bitmap,x.header,x.rest,x.addition⟩
def output (x : StreamLeaf) : Word := ETHSharpOuter.SparseDfs.Event.wire (.inr x.event)

/-- Measured branch-free leaf event adapter. The old physical count
and pending stack are retained and the request is exactly header plus
current bitmap. The leaf evaluator's contract remains the real
FileCall premise of linked_sharp_walk; no count is supplied on tape. -/
theorem actual_leaf_adapter : Prints input output := by
  let s:=input
  have body : Prints s (fun x=>stateFile x.header (pair (childFrame x.fuel x.bitmap) x.rest) (mask x.addition.width x.addition.old)) :=
    dropOne _ _
  have hdr : Prints s (fun x=>x.header) := body.first
  have pair_ : Prints s (fun x=>pair (pair (childFrame x.fuel x.bitmap) x.rest) (mask x.addition.width x.addition.old)) := body.second
  have part : Prints s (fun x=>pair (tally x.fuel) x.bitmap) := pair_.first.first
  exact ((hdr.both part.second).both (hdr.both (pair_.first.second.both pair_.second))).tag true
end StreamLeaf

#print axioms StreamLeaf.actual_leaf_adapter
end ETHSharpOuter.SparseDfs.Flower




