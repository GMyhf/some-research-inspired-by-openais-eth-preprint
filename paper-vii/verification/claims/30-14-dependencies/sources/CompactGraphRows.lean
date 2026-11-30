import QueryFrame
import VacantSeatSerialization

namespace Paper7.DiagonalFrontend.CompactGraphRows
open QueryFrame (frame)
open VacantSeats (rowBlock rowBytes)

/-- Two ordered ports to each right-hand degree-two occurrence tensor.
The left endpoint names use variables first and clauses second. Y is
the column flag, X the row flag, as in NativeGraphTrial.rawEdges. -/
def occurrenceRows (vars : Nat) (r : Nat × Nat × Bool) (i : Nat) :
    List (Nat×Nat×Bool×Bool) :=
  [(r.1,1+i,false,false),(vars+r.2.1,1+i,true,r.2.2)]

def allRows (vars : Nat) (rs : List (Nat × Nat × Bool)) :
    List (Nat×Nat×Bool×Bool) :=
  rs.zipIdx.flatMap (fun (r,i)=>occurrenceRows vars r i)

theorem count_aux (vars : Nat) (rs : List ((Nat×Nat×Bool)×Nat)) :
    (rs.flatMap (fun (r,i)=>occurrenceRows vars r i)).length=2*rs.length := by
  induction rs with
  | nil=>rfl
  | cons h t ih=>
    change (List.flatMap _ (h::t)).length=2*(t.length+1)
    rw [List.flatMap_cons,List.length_append,ih]
    cases h <;> simp [occurrenceRows] <;> omega

theorem count (vars : Nat) (rs : List (Nat × Nat × Bool)) :
    (allRows vars rs).length=2*rs.length := by
  rw [allRows,count_aux,List.length_zipIdx]

def geometry (vars leftW rightW : Nat) (rs : List (Nat×Nat×Bool)) : List Bool :=
  rowBlock leftW rightW (allRows vars rs)

theorem geometry_length (vars leftW rightW : Nat) (rs : List (Nat×Nat×Bool)) :
    (geometry vars leftW rightW rs).length=2*rs.length*(leftW+rightW+2) := by
  rw [geometry,VacantSeats.block_length,count]

/-- Structural ABI after producing the seven-field tuple and the native
row bytes. It must not be mistaken for a checked ordinary machine. -/
def source (fieldTuple graph descriptor : List Bool) : List Bool :=
  frame fieldTuple (frame graph descriptor)

theorem source_unpack (fieldTuple graph descriptor : List Bool) :
    (QueryFrame.split (source fieldTuple graph descriptor)).bind
      (fun (fields,tail)=> (QueryFrame.split tail).map
        (fun (edges,desc)=>(fields,edges,desc))) =
      some (fieldTuple,graph,descriptor) := by
  simp only [source,QueryFrame.exact,Option.bind_some,Option.map_some]

theorem source_length (fieldTuple graph descriptor : List Bool) :
    (source fieldTuple graph descriptor).length =
      2*fieldTuple.length+2*graph.length+descriptor.length+2 := by
  rw [source,QueryFrame.length,QueryFrame.length]; omega

example : allRows 2 [(0,0,true),(1,0,false)]=
    [(0,1,false,false),(2,1,true,true),(1,2,false,false),(2,2,true,false)] := by decide

#print axioms count
#print axioms geometry_length
#print axioms source_unpack
#print axioms source_length
end Paper7.DiagonalFrontend.CompactGraphRows
