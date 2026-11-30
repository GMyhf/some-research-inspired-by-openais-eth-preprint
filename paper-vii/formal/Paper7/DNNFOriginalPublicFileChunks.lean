import Paper7.DNNFOriginalPublicProjectedFields

/-! A fixed six-section row represents a variable-length file record.
Removing inactive slots gives the exact old codec; the physical writer
will use the same active and data bits in the same order. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
open BitStream OrdinaryFile OrdinaryFile.Writer

inductive Section where | first | second | names | flag | left | right
  deriving DecidableEq
def sections : List Section:=[.first,.second,.names,.flag,.left,.right]
structure Chunk where
  size : ℕ
  on : Bool
  value : ℕ→Bool
def one (b : Bool) (on_ : Bool:=true):Chunk:=⟨1,on_,fun _=>b⟩
def empty : Chunk:=⟨0,false,fun _=>false⟩
def Chunk.pair (C : Chunk) (j : ℕ):PairBit:=(decide (j<C.size) && C.on,C.value j)
def Chunk.payload (C : Chunk):List Bool:=if C.on then (List.range C.size).map C.value else []
def select (p : PairBit):Option Bool:=if p.1 then some p.2 else none
def chunkList (K : ℕ) (C : Chunk):=(List.range K).map C.pair

theorem compact (K n : ℕ) (on_ : Bool) (value_ : ℕ→Bool) (fit:n≤K):
    ((List.range K).filterMap (fun j=>if decide (j<n) && on_ then some (value_ j) else none))=
      if on_ then (List.range n).map value_ else []:=by
  cases on_ with
  | false=>simp
  | true=>
    simp only [Bool.and_true,decide_eq_true_eq,if_true]
    induction K with
    | zero=>have :=Nat.eq_zero_of_le_zero fit;subst n;rfl
    | succ K ih=>
      by_cases h:n≤K
      · rw [List.range_succ,List.filterMap_append,ih h]
        simp [show ¬K<n by omega]
      · have eq:n=K+1:=by omega
        rw [eq,List.range_succ,List.filterMap_append,List.map_append]
        have keep:((List.range K).filterMap (fun j=>if j<K+1 then some (value_ j) else none))=(List.range K).map value_:=by
          rw [←List.filterMap_eq_map];apply List.filterMap_congr;intro a ha
          simp [show a<K+1 from (List.mem_range.mp ha).trans (Nat.lt_succ_self _)]
        rw [keep];simp

theorem chunk_payload (K : ℕ) (C : Chunk) (size:C.size≤K):(chunkList K C).filterMap select=C.payload:=by
  rw [chunkList,List.filterMap_map]
  exact compact K C.size C.on C.value size

def heading (g : ℕ):Section→Chunk
  | .first=>⟨addressWidth (g+1),true,fun _=>true⟩
  | .second=>one false
  | .names=>⟨addressWidth (g+1),true,fun j=>g.testBit j⟩
  | _=>empty

def record (e : V≃Fin m) (z : Gate V (Fin i)):Section→Chunk
  | .first=>one (gatePins e z .nonConstant)
  | .second=>one (gatePins e z .branch) (gatePins e z .nonConstant)
  | .names=>⟨addressWidth m,gatePins e z .nonConstant && !(gatePins e z .branch),fun j=>(nameNumber e z).testBit j⟩
  | .flag=>one (gatePins e z .flag)
  | .left=>⟨addressWidth i,gatePins e z .nonConstant && gatePins e z .branch,fun j=>(childNumber z false).testBit j⟩
  | .right=>⟨addressWidth i,gatePins e z .nonConstant && gatePins e z .branch,fun j=>(childNumber z true).testBit j⟩

def ending (g r : ℕ):Section→Chunk | .first=>⟨addressWidth g,true,fun j=>r.testBit j⟩ | _=>empty
def row (K : ℕ) (f : Section→Chunk):=sections.flatMap (fun z=>chunkList K (f z))

theorem row_payload (K : ℕ) (f : Section→Chunk) (size:∀z,(f z).size≤K):
    (row K f).filterMap select=sections.flatMap (fun z=>(f z).payload):=by
  unfold row
  induction sections with
  | nil=>rfl
  | cons z zs ih=>rw [List.flatMap_cons,List.filterMap_append,chunk_payload K _ (size z),ih,List.flatMap_cons]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output.row_payload
