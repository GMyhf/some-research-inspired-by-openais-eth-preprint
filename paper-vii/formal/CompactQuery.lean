import ChronologicalClone
import CompactGraphRows

namespace Paper7.DiagonalFrontend.CompactQuery
open ChronologicalClone
open NativeSeatCoordinates (oldRecords)

def tuple : List Nat → List Bool
  | [] => []
  | x::xs => QueryFrame.frame (List.replicate x true) (tuple xs)

theorem tuple_length (xs : List Nat) :
    (tuple xs).length=2*xs.sum+xs.length := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    simp only [tuple,QueryFrame.length,List.length_replicate,ih,List.sum_cons,List.length_cons]
    omega

def fields (n : Nat) (F : Raw) (s delta p : Nat) : List Nat :=
  let h := (oldRecords F).length
  let cv := n+h
  let R := h+2*cv
  [2*R, cv+(F.length+cv), 1+R,s,delta,p,1]

def width (n : Nat) : Nat := if n=0 then 0 else n.log2+1

/-- Executable list-level sender for an explicit chronological-clone
occurrence graph, in the seven-field frozen ABI. The canonical descriptor,
positive schedule constants, and precision are separate arguments. -/
def bytes (n : Nat) (F : Raw) (s delta p : Nat) (descriptor : List Bool) :
    List Bool :=
  let cv := n+(oldRecords F).length
  let R := occurrences n F
  let V := cv+(F.length+cv)
  let H := 1+R.length
  CompactGraphRows.source (tuple (fields n F s delta p))
    (CompactGraphRows.geometry cv (width V) (width H) R) descriptor

theorem shape (n : Nat) (F : Raw) (s delta p : Nat) (descriptor : List Bool) :
    let cv:=n+(oldRecords F).length
    let R:=(oldRecords F).length+2*cv
    let V:=cv+(F.length+cv)
    let H:=1+R
    (bytes n F s delta p descriptor).length =
      2*(2*(fields n F s delta p).sum+7) + 2*(2*R*(width V+width H+2)) +
        descriptor.length+2 := by
  simp only [bytes,CompactGraphRows.source_length,tuple_length,CompactGraphRows.geometry_length,
    occurrence_count]
  rfl

example : fields 2 [[(1,true)],[(1,false),(0,true)]] 120 8 96 =
  [26,12,14,120,8,96,1] := by decide

#print axioms tuple_length
#print axioms shape
end Paper7.DiagonalFrontend.CompactQuery
