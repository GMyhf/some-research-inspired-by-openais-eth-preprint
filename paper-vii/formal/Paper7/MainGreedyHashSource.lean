import Paper7.MainGreedyHashOriginal
import Paper7.MainGreedyHashRead

/-! Physical signed literals and sequential access to a clause on the
underlying CNF tape. This charges the address and source scan even when the
selected sparse equation is formed from an unindexed clause file. -/
namespace Paper7.MainGreedy
open DefinitionalCNF

def literalWord {n:ℕ} (l:Literal (Fin n)):=l.2::nameBits l.1
def clauseWord {n:ℕ}:Clause (Fin n)→List Bool:=binaryList literalWord
def cnfWord {n:ℕ}:CNF (Fin n)→List Bool:=binaryList clauseWord

def readLiteral (n:ℕ):Reader (Literal (Fin n))
  | []=>none
  | b::xs=>do let (i,rest)←(BitStream.address n).parse xs;return ((i,b),rest)

theorem clause_read (n:ℕ) (c:Clause (Fin n)) (tail:List Bool):
    readList (readLiteral n) (clauseWord c++tail)=some (c,tail):=by
  apply inverse_list;intro l t
  change (do let (i,rest)←(BitStream.address n).parse (nameBits l.1++t);return ((i,l.2),rest))=_
  have addr:(BitStream.address n).parse (BitStream.low (Nat.clog 2 n) l.1.val t)=some (l.1,t):=(BitStream.address n).parse_put l.1 t
  rw [nameBits,low_tail,addr];rfl

def skipTo (n:ℕ):ℕ→Reader (Clause (Fin n))
  | 0=>readList (readLiteral n)
  | j+1=>fun bs=>do let (_,tail)←readList (readLiteral n) bs;skipTo n j tail

def seek (n j:ℕ) (source:List Bool):Option (Clause (Fin n)):=do
  let (_,inside)←BitStream.readUnary source
  let (c,_)←skipTo n j inside
  return c

theorem seek_known {n:ℕ} (F:CNF (Fin n)) (e:Fin F.length):seek n e.val (cnfWord F)=some (F.get e):=by
  have aux (G:CNF (Fin n)) (j:Fin G.length) (tail:List Bool):skipTo n j.val (G.flatMap clauseWord++tail)=
      some (G.get j,(G.drop (j.val+1)).flatMap clauseWord++tail):=by
    induction G with
    | nil=>exact Fin.elim0 j
    | cons c cs ih=>
      refine Fin.cases ?_ (fun t=>?_) j
      · rw [List.flatMap_cons,List.append_assoc];exact clause_read n c _
      · rw [List.flatMap_cons,List.append_assoc];change (do let (_,ys)←readList (readLiteral n) _;skipTo n t.val ys)=_
        rw [clause_read];exact ih t
  unfold seek cnfWord binaryList;rw [header_ok,BitStream.unary_inverse]
  have hh:=aux F e [];rw [List.append_nil] at hh
  change ((skipTo n e.val (F.flatMap clauseWord)).bind (fun z=>some z.1))=_
  rw [hh];rfl

def fromTape {n:ℕ} (F:CNF (Fin n)) (e:Fin F.length):Clause (Fin n):=(seek n e.val (cnfWord F)).getD []

theorem actual_requests {n:ℕ} (F:CNF (Fin n)) (A:List (Row F.length)):
    compiled (fromTape F) A=compiled F.get A:=by
  have same:fromTape F=F.get:=by funext e;simp [fromTape,seek_known]
  rw [same]

def seekBudget (F:CNF (Fin n)):=16*((cnfWord F).length+1)^2

def lookupFee {m:ℕ} (bank:List (Row m)) (readPrice:ℕ):=total bank (fun r=>r.length*readPrice)

theorem lookup_fee {m:ℕ} (bank:List (Row m)) (L K readPrice:ℕ) (size:bank.length≤K) (width:∀r∈bank,r.length≤L):
    lookupFee bank readPrice≤K*L*readPrice:=by
  have bound:=total_le bank (fun r=>r.length*readPrice) (fun _=>L*readPrice) (fun r hr=>Nat.mul_le_mul_right _ (width r hr))
  rw [total_const] at bound;exact bound.trans ((Nat.mul_le_mul_right _ size).trans_eq (Nat.mul_assoc ..).symm)

theorem all_lookups {n p d:ℕ} (F:CNF (Fin n)) (A:List (Row F.length)) (pos:0<F.length)
    (base:A.length≤3*n) (initialWidth:∀r∈A,r.length≤d) (j:ℕ) (stage:j<3*n):
    total (rows F.length p) (fun r=>lookupFee (r::freeze (cube n) (violation F.get) p A j) (seekBudget F))≤
      (2*F.length)^p*((6*n)*max d p*seekBudget F):=by
  have b (r:Row F.length) (hr:r∈rows F.length p):=candidate_size (cube n) (violation F.get) A j pos stage base initialWidth r hr
  have h:=total_le (rows F.length p) _ (fun _=>(6*n)*max d p*seekBudget F)
    (fun r hr=>lookup_fee _ _ _ _ (b r hr).1 (b r hr).2)
  simpa only [total_const,count] using h

end Paper7.MainGreedy
#print axioms Paper7.MainGreedy.seek_known
#print axioms Paper7.MainGreedy.all_lookups
