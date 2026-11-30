import Paper7.AlgebraPermissionSchedule
import Paper7.CircuitEncodingFile

/-! Self-describing binary files for the actual indexed literals, not
a numerical length assigned to an abstract incidence set. Clause
arities are unary and every variable pointer has the advertised width. -/
namespace Paper7.PermissionIndexedFile
open DefinitionalCNF OrdinaryPermissions CircuitEncoding.Code

variable {n:ℕ}
def literals (B:ℕ):Clause (Fin n)→List Bool
  | []=>[]
  | h::t=>h.2::field B h.1.val++literals B t

def clauses (B:ℕ):CNF (Fin n)→List Bool
  | []=>[]
  | c::F=>List.replicate c.length true++[false]++literals B c++clauses B F

def readLiterals (n B:ℕ):ℕ→List Bool→Option (Clause (Fin n)×List Bool)
  | 0,s=>some ([],s)
  | _+1,[]=>none
  | k+1,sign::s=>do
    let a←readNumber B s
    if h:a.1<n then
      let tail← readLiterals n B k a.2
      return ((⟨a.1,h⟩,sign)::tail.1,tail.2)
    else none

def readClauses (n B:ℕ):ℕ→List Bool→Option (CNF (Fin n)×List Bool)
  | 0,s=>some ([],s)
  | m+1,s=>do
    let a←readUnary s
    let c←readLiterals n B a.1 a.2
    let F←readClauses n B m c.2
    return (c.1::F.1,F.2)

theorem literals_read (B:ℕ)(room:n≤2^B)(c:Clause (Fin n))(s:List Bool):
    readLiterals n B c.length (literals B c++s)=some (c,s):=by
  induction c with
  | nil=>rfl
  | cons h t ih=>simp [readLiterals,literals,List.append_assoc,read_field _ _ (h.1.isLt.trans_le room),h.1.isLt,ih]

theorem clauses_read (B:ℕ)(room:n≤2^B)(F:CNF (Fin n))(s:List Bool):
    readClauses n B F.length (clauses B F++s)=some (F,s):=by
  induction F with
  | nil=>rfl
  | cons c t ih=>simp [readClauses,clauses,List.append_assoc,unary_ok,literals_read _ room,ih]

def width (n m:ℕ):ℕ:=Nat.clog 2 (n+m+1)
def write (F:CNF (Fin n)):List Bool:=
  let B:=width n F.length
  List.replicate B true++[false]++field B n++field B F.length++clauses B F

abbrev Pack:=(n:ℕ)×CNF (Fin n)
def parse (f:List Bool):Option (Pack×List Bool):=do
  let b←readUnary f
  let n←readNumber b.1 b.2
  let m←readNumber b.1 n.2
  let F←readClauses n.1 b.1 m.1 m.2
  return (⟨n.1,F.1⟩,F.2)

theorem read (F:CNF (Fin n))(s:List Bool):parse (write F++s)=some (⟨n,F⟩,s):=by
  let B:=width n F.length
  have room:n+F.length+1≤2^B:=Nat.le_pow_clog (by decide) _
  have nr:n<2^B:=by omega
  have fr:F.length<2^B:=by omega
  change parse ((List.replicate B true++[false]++field B n++field B F.length++clauses B F)++s)=_
  simp only [List.append_assoc,List.cons_append,List.nil_append,parse,unary_ok,bind,pure,Option.bind_some,
    read_field B n nr,read_field B F.length fr,clauses_read B nr.le]

theorem literal_length (B:ℕ)(c:Clause (Fin n)):(literals B c).length=c.length*(B+1):=by
  induction c with | nil=>simp [literals] | cons h t ih=>simp [literals,field_length,ih,Nat.succ_mul];omega

theorem clause_length (B:ℕ)(F:CNF (Fin n)):(clauses B F).length=F.length+lengthSum F*(B+2):=by
  induction F with
  | nil=>simp [clauses,lengthSum]
  | cons c t ih=>simp only [clauses,List.length_append,List.length_replicate,List.length_cons,List.length_nil,literal_length,ih]
                 change _=_+(c.length+lengthSum t)*(B+2)
                 ring

theorem length (F:CNF (Fin n)):
    (write F).length=3*width n F.length+1+F.length+lengthSum F*(width n F.length+2):=by
  simp only [write,List.length_append,List.length_replicate,List.length_cons,List.length_nil,field_length,clause_length];omega

variable {V:Type}[Fintype V]
noncomputable def numbered (F:CNF V):CNF (Fin (Fintype.card V)):=rename (Fintype.equivFin V) F
noncomputable def file (F:CNF V):List Bool:=write (numbered F)

theorem recovered (F:CNF V)(s:List Bool):parse (file F++s)=some (⟨Fintype.card V,numbered F⟩,s):=read _ _

theorem shape (F:CNF V):(numbered F).length=F.length ∧ lengthSum (numbered F)=lengthSum F:=by
  simp [numbered,rename,lengthSum,List.map_map,Function.comp_def]

theorem original_length (F:CNF V):
    (file F).length=3*width (Fintype.card V) F.length+1+F.length+lengthSum F*(width (Fintype.card V) F.length+2):=by
  unfold file;rw [length,(shape F).1,(shape F).2]

#print axioms recovered
#print axioms original_length
end Paper7.PermissionIndexedFile
