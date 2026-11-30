import CompactQuery

namespace Paper7.DiagonalFrontend.CertifiedCloneOrder
open ChronologicalClone
open NativeSeatCoordinates (LiteralRecord oldRecords)

/-- The certificate lists all serial occurrence IDs in proposed cycle order;
filtering by owner yields each fiber's order. The order among different
fibers has no semantic effect. -/
def legal (h : Nat) (certificate : List Nat) : Bool :=
  decide (certificate.length=h ∧ certificate.Nodup ∧ (∀ i ∈ certificate, i<h) ∧
    (∀ i ∈ List.range h, i ∈ certificate))

theorem checks (h : Nat) (certificate : List Nat) :
    legal h certificate=true ↔
      certificate.length=h ∧ certificate.Nodup ∧ (∀ i ∈ certificate, i<h) ∧
      (∀ i ∈ List.range h, i ∈ certificate) :=
  by simp [legal]

def fiber (rs : List LiteralRecord) (certificate : List Nat) (owner : Nat) : List Nat :=
  certificate.filter (fun i => (rs[i]?).any (fun r=>r.variableId==owner))

theorem fiber_legal (rs : List LiteralRecord) (certificate : List Nat) (owner : Nat)
    (ok : legal rs.length certificate=true) :
    (fiber rs certificate owner).Nodup ∧
      ∀ i, i ∈ fiber rs certificate owner ↔ (rs[i]?).any (fun r=>r.variableId==owner)=true := by
  have h := (checks rs.length certificate).mp ok
  refine ⟨h.2.1.filter _,?_⟩
  intro i
  rw [fiber,List.mem_filter]
  constructor
  · exact And.right
  · intro good
    have hi : i<rs.length := by
      by_cases yes : i<rs.length
      · exact yes
      · rw [List.getElem?_eq_none (Nat.le_of_not_gt yes)] at good
        cases good
    exact ⟨h.2.2.2 i (List.mem_range.mpr hi),good⟩

def next (n owner : Nat) (members : List Nat) (id : Nat) : Nat :=
  if id=owner then
    match members with | []=>owner | a::_=>n+a
  else
    match (members.dropWhile (fun j=>n+j != id)).drop 1 with
    | []=>owner
    | a::_=>n+a

def cycles (n c : Nat) (rs : List LiteralRecord) (certificate : List Nat) :
    List (Nat×Nat×Bool) :=
  (carrier n rs).zipIdx.flatMap (fun ((id,owner),i)=>
    [(id,c+i,false),(next n owner (fiber rs certificate owner) id,c+i,true)])

def ordered (n : Nat) (F : Raw) (certificate : List Nat) :=
  let rs:=oldRecords F
  originalRows n rs ++ cycles n F.length rs certificate

/-- Certificate is checked as data by the pure generator. It is not
supplied by a presumed free oracle or recovered from bare CNF. -/
def print (n : Nat) (F : Raw) (s delta p : Nat) (descriptor : List Bool)
    (certificate : List Nat) : Option (List Bool) :=
  if legal (oldRecords F).length certificate then
    let cv:=n+(oldRecords F).length
    let R:=ordered n F certificate
    let V:=cv+(F.length+cv)
    let H:=1+R.length
    some (CompactGraphRows.source (CompactQuery.tuple (CompactQuery.fields n F s delta p))
      (CompactGraphRows.geometry cv (CompactQuery.width V) (CompactQuery.width H) R) descriptor)
  else none

theorem same_fibers (n : Nat) (F : Raw) (a b : List Nat)
    (same : ∀ v, fiber (oldRecords F) a v = fiber (oldRecords F) b v) :
    ordered n F a = ordered n F b := by
  dsimp [ordered,cycles]
  apply congrArg (List.append (originalRows n (oldRecords F)))
  apply congrArg (fun f=>List.flatMap f (carrier n (oldRecords F)).zipIdx)
  funext x
  obtain ⟨⟨id,v⟩,i⟩:=x
  simp only [same v]

theorem print_bit_identical (n : Nat) (F : Raw) (s delta p : Nat) (d : List Bool)
    (a b : List Nat)
    (ha : legal (oldRecords F).length a=true)
    (hb : legal (oldRecords F).length b=true)
    (same : ∀ v, fiber (oldRecords F) a v = fiber (oldRecords F) b v) :
    print n F s delta p d a=print n F s delta p d b := by
  simp only [print,ha,hb,if_true,same_fibers n F a b same]

theorem invalid_cannot_emit (n : Nat) (F : Raw) (s delta p : Nat) (d : List Bool)
    (a : List Nat) (h : legal (oldRecords F).length a=false) :
    print n F s delta p d a=none := by simp [print,h]

example : legal 3 [2,0,1]=true ∧ legal 3 [2,2,1]=false := by decide
example : fiber (oldRecords [[(0,true)],[(1,false),(0,false)]]) [2,0,1] 0=[2,0] := by decide

#print axioms checks
#print axioms fiber_legal
#print axioms same_fibers
#print axioms print_bit_identical
#print axioms invalid_cannot_emit
end Paper7.DiagonalFrontend.CertifiedCloneOrder
