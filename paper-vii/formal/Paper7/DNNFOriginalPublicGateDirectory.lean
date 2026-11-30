import Paper7.DNNFOriginalPublicGateFormulas

/-! One statically bounded list of fields covers the full five-row gate
cell. A public column selects a field and its binary position without
data-dependent random access. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula
open SourceTape SourceTape.BagSource OrdinaryFile.Writer Origins.Operand

inductive Column where | nonConstant | branch | flag | name | child (side : Bool)
def Column.query (j : α):Column→Query α
  | .nonConstant=>.nonConstant | .branch=>.branch | .flag=>.flag | .name=>.label j | .child s=>.child s j
def Column.number : Column→ℕ | .nonConstant=>0 | .branch=>1 | .flag=>2 | .name=>3 | .child false=>4 | .child true=>5
def columns : List Column:=[.nonConstant,.branch,.flag,.name,.child false,.child true]
def parts : List Part:=[.low,.high,.left,.right,.result]
def directory : List (Part×Column):=parts.flatMap (fun z=>columns.map (fun c=>(z,c)))
def number (z : Part) (c : Column):=z.number.val*6+c.number

theorem directory_size:directory.length=30:=rfl
theorem has_field (z : Part) (c : Column):directory[number z c]?=some (z,c):=by
  cases z <;> cases c <;> (try rename_i b;cases b) <;> rfl

def Column.ofPin : GatePin a s→Column
  | .nonConstant=>.nonConstant | .branch=>.branch | .flag=>.flag | .label _=>.name | .child b _=>.child b
def digit : GatePin a s→ℕ | .label j=>j.val | .child _ j=>j.val | _=>0
theorem pin_query (q : GatePin a s):(Column.ofPin q).query (digit q)=typed q:=by cases q <;> rfl
theorem column_map (f : α→β) (c : Column) (j : α):(c.query j).map f=c.query (f j):=by cases c <;> rfl

def lookup (K : ℕ) (value_ : Part→Query ℕ→Bool):List (Part×Column)→ℕ→Bool
  | [],_=>false
  | (z,q)::xs,j=>if j<K then value_ z (q.query j) else lookup K value_ xs (j-K)

theorem lookup_at (K : ℕ) (V : Part→Query ℕ→Bool) (xs : List (Part×Column)) (i : ℕ) (x : Part×Column)
    (at_:xs[i]?=some x) (j : ℕ) (low:j<K):lookup K V xs (i*K+j)=V x.1 (x.2.query j):=by
  induction xs generalizing i with
  | nil=>simp at at_
  | cons y ys ih=>
    obtain ⟨z,q⟩:=y
    cases i with
    | zero=>simp only [List.getElem?_cons_zero,Option.some.injEq] at at_;subst x;simp [lookup,low]
    | succ i=>
      simp only [List.getElem?_cons_succ] at at_
      rw [lookup,Nat.succ_mul,if_neg (by omega),show i*K+K+j-K=i*K+j by omega];exact ih i at_

def dispatch (p : Ports (Term d)) (i k : Term d):List (Part×Column)→Term d→Formula d
  | [],_=>.fixed false
  | (z,q)::xs,j=>whenLT j p.bound (emitCell p i k z (q.query j)) (dispatch p i k xs (j.minus p.bound))

theorem dispatch_value {p : Ports (Term d)} {v : Fin d→ℕ} {P : RecordPlan Bool a w} (D:Data (p.values v) P mem)
    (i k : Term d) (t : Fin P.layout.count) (r : Fin (2^w)) (iv:i.eval v=t.val) (kv:k.eval v=r.val) (xs : List (Part×Column)) (j : Term d):
    (dispatch p i k xs j).Yields v mem (p.end_.eval v)
      (lookup (p.bound.eval v) (fun z q=>(template z q).value (atomValue P t r)) xs (j.eval v)):=by
  induction xs generalizing j with
  | nil=>exact fixed_yields ..
  | cons x xs ih=>
    obtain ⟨z,q⟩:=x
    have yes:=emits_cell D i k t r iv kv z (q.query j)
    rw [column_map] at yes
    exact lift_lt j p.bound _ _ yes (ih (j.minus p.bound))

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.dispatch_value
