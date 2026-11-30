import NativeSeatCoordinates

namespace Paper7.DiagonalFrontend.ChronologicalClone
open NativeSeatCoordinates (LiteralRecord oldRecords)

abbrev Raw := List (List (Nat × Bool))

/-- Every original variable keeps its bare number. Literal copies have
number n+i. Each original variable's cycle follows the serial input
order. This is an explicit order, not a claim about Classical.choice
inside the frozen CNFCloning implementation. -/
def carrier (n : Nat) (rs : List LiteralRecord) : List (Nat × Nat) :=
  (List.range n).map (fun v=>(v,v)) ++
    rs.zipIdx.map (fun (r,i)=>(n+i,r.variableId))

def successor (n : Nat) (rs : List LiteralRecord) (id owner : Nat) : Nat :=
  match rs.zipIdx.find? (fun (r,i)=> decide (id<n+i) && decide (r.variableId=owner)) with
  | some (_,i) => n+i
  | none => owner

def originalRows (n : Nat) (rs : List LiteralRecord) : List (Nat×Nat×Bool) :=
  rs.zipIdx.map (fun (r,e)=>(n+e,r.clauseId,r.positive))

def cycleRows (n c : Nat) (rs : List LiteralRecord) : List (Nat×Nat×Bool) :=
  (carrier n rs).zipIdx.flatMap
    (fun ((id,v),i)=>[(id,c+i,false),(successor n rs id v,c+i,true)])

def occurrences (n : Nat) (F : Raw) : List (Nat×Nat×Bool) :=
  let rs := oldRecords F
  originalRows n rs ++ cycleRows n F.length rs

theorem carrier_len (n : Nat) (rs : List LiteralRecord) :
    (carrier n rs).length=n+rs.length := by simp [carrier]

private theorem flatpair_length {α β : Type} (xs : List α) (u v : α→β) :
    (xs.flatMap (fun x=>[u x,v x])).length=2*xs.length := by
  induction xs with
  | nil=>rfl
  | cons x t ih=>
    change (List.flatMap _ (x::t)).length=2*(t.length+1)
    rw [List.flatMap_cons,List.length_append,ih]
    simp; omega

theorem occurrence_count (n : Nat) (F : Raw) :
    (occurrences n F).length=(oldRecords F).length+2*(n+(oldRecords F).length) := by
  simp only [occurrences,originalRows,cycleRows,List.length_append,List.length_map,
    List.length_zipIdx]
  rw [flatpair_length,List.length_zipIdx,carrier_len]

example : occurrences 2 [[(1,true)],[(1,false),(0,true)]] =
  [(2,0,true),(3,1,false),(4,1,true),(0,2,false),(4,2,true),
   (1,3,false),(2,3,true),(2,4,false),(3,4,true),(3,5,false),(1,5,true),
   (4,6,false),(0,6,true)] := by decide

#print axioms carrier_len
#print axioms occurrence_count
end Paper7.DiagonalFrontend.ChronologicalClone
