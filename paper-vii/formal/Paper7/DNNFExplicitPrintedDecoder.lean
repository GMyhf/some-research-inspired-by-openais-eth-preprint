import Paper7.DNNFExplicitPrintedEdges

namespace Paper7.DNNF.Explicit.Printed
open CounterBank

def readNat : List Token→Option (ℕ×List Token)
  | some true::xs=>do
    let (n,rest)←readNat xs
    pure (n+1,rest)
  | some false::xs=>some (0,xs)
  | _=>none

theorem read_unary (n : ℕ) (rest : List Token) :
    readNat (unary n++rest)=some (n,rest) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    simp only [unary,List.replicate_succ,List.cons_append] at ih ⊢
    change (do let (m,ys)←readNat (List.replicate n (some true)++[some false]++rest)
               pure (m+1,ys))=some (n+1,rest)
    rw [ih]
    rfl

def readEdge (xs : List Token) : Option (Edge×List Token) := do
  let (a,xs)←readNat xs
  let (b,xs)←readNat xs
  let (c,xs)←readNat xs
  let (d,xs)←readNat xs
  pure (((a,b),(c,d)),xs)

theorem read_edge (e : Edge) (rest : List Token) :
    readEdge (edgeWord e++rest)=some (e,rest) := by
  unfold edgeWord edgeCode readEdge
  simp [List.append_assoc,read_unary]

def readEdges : ℕ→List Token→Option (List Edge)
  | _,[]=>some []
  | 0,_::_=>none
  | fuel+1,x::xs=>do
    let (e,rest)←readEdge (x::xs)
    let es←readEdges fuel rest
    pure (e::es)

theorem edge_nonempty (e : Edge) : edgeWord e≠[] := by
  simp [edgeWord,edgeCode,unary]

theorem read_edges (es : List Edge) (fuel : ℕ) (enough : es.length≤fuel) :
    readEdges fuel (es.flatMap edgeWord)=some es := by
  induction es generalizing fuel with
  | nil=>cases fuel <;> rfl
  | cons e es ih=>
    cases fuel with
    | zero=>simp at enough
    | succ fuel=>
      have tail:es.length≤fuel:=by simpa using enough
      have ne:=edge_nonempty e
      obtain ⟨x,xs,eq⟩:=List.exists_cons_of_ne_nil ne
      have first:=read_edge e (es.flatMap edgeWord)
      simp only [List.flatMap_cons,eq,List.cons_append,readEdges]
      simp only [eq,List.cons_append] at first
      rw [first]
      change (readEdges fuel (es.flatMap edgeWord)).bind (fun rest=>some (e::rest))=some (e::es)
      rw [ih fuel tail]
      rfl

theorem actual_file (N : ℕ) : readEdges (4*(N*N)) (graphCode N)=some (entries N) := by
  rw [←graph_code]
  exact read_edges _ _ (entries_length N)

#print axioms actual_file
end Paper7.DNNF.Explicit.Printed
