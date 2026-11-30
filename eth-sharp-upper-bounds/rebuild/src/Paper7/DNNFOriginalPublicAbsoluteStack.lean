import Paper7.DNNFOriginalPublicArity

/-! A postfix stack of completed root addresses yields both absolute
child references at each normalized row. The syntax proof includes
every unary identity slot introduced along a normalization bridge. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Absolute
open OrdinarySource BitRows

def pop : Arity→ℕ | .atom=>0 | .unary=>1 | .binary=>2
def push (a : Arity) (i : ℕ) (stack : List ℕ):=i::stack.drop (pop a)
def peek (a : Arity) (stack : List ℕ) : Link:=
  match a with | .atom=>⟨none,none⟩ | .unary=>⟨stack[0]?,stack[0]?⟩ | .binary=>⟨stack[1]?,stack[0]?⟩
def survey : List Arity→ℕ→List ℕ→List Link×List ℕ
  | [],_,stk=>([],stk)
  | a::as_,i,stk=>
    let r:=survey as_ (i+1) (push a i stk)
    (peek a stk::r.1,r.2)
def address (i : ℕ) (p : Link):Link:=⟨p.first.map (i-·),p.second.map (i-·)⟩
def addresses : ℕ→List Link→List Link
  | _,[]=>[] | i,p::ps=>address i p::addresses (i+1) ps

theorem append_survey (as_ bs : List Arity) (i : ℕ) (stk : List ℕ):
    survey (as_++bs) i stk=
      let p:=survey as_ i stk
      let q:=survey bs (i+as_.length) p.2
      (p.1++q.1,q.2):=by
  induction as_ generalizing i stk with
  | nil=>simp [survey]
  | cons a as_ ih=>simp only [List.cons_append,survey,ih,List.length_cons,show i+1+as_.length=i+(as_.length+1) from by omega]

theorem append_addresses (ps qs : List Link) (i : ℕ):
    addresses i (ps++qs)=addresses i ps++addresses (i+ps.length) qs:=by
  induction ps generalizing i with
  | nil=>simp [addresses]
  | cons p ps ih=>simp only [List.cons_append,addresses,ih,List.length_cons,show i+1+ps.length=i+(ps.length+1) from by omega]

theorem count_positive (t : Layout):0<t.count:=by cases t <;> simp [Layout.count]

theorem surveyed (t : Layout) (i : ℕ) (stk : List ℕ):
    survey (encoded t) i stk=(addresses i (offsets t),(i+t.count-1)::stk):=by
  induction t generalizing i stk with
  | leaf=>simp [encoded,offsets,survey,peek,push,pop,addresses,address,Layout.count]
  | one t ih=>
    simp only [encoded,offsets,append_survey,append_addresses,ih,encoded_length,offsets_length,survey,peek,push,pop,
      List.getElem?_cons_zero,List.drop_succ_cons,List.drop_zero,addresses,address,Option.map_some,Layout.count]
    simp only [←Nat.add_assoc,Nat.add_one_sub_one]
  | two l r hl hr=>
    have idx:i+l.count+r.count-(r.count+1)=i+l.count-1:=by omega
    simp only [encoded,offsets,append_survey,append_addresses,hl,hr,encoded_length,offsets_length,List.length_append,survey,
      peek,push,pop,List.getElem?_cons_zero,List.getElem?_cons_succ,List.drop_succ_cons,List.drop_zero,addresses,address,
      Option.map_some,Layout.count]
    simp only [←Nat.add_assoc,idx,Nat.add_one_sub_one]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Absolute
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Absolute.surveyed
