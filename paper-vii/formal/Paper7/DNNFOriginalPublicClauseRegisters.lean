import Paper7.DNNFOriginalPublicLocalFold
import Paper7.WordMultiTapeCounterOffsets

/-! Nine permanent head positions hold the source coordinates. The three
other ordinary counter tapes start and finish each scalar operation at
their origins. Arithmetic and clearing use the physical unary macros. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt

structure Scalars where
  start : ℕ
  length : ℕ
  raw : ℕ
  digits : ℕ
  width : ℕ
  bags : ℕ
  masks : ℕ
  pos : ℕ
  leaf : ℕ

inductive Key where | start | length | raw | digits | width | bags | masks | pos | leaf deriving DecidableEq
def Key.reg : Key→Fin 12
  | .start=>0 | .length=>1 | .raw=>2 | .digits=>3 | .width=>4 | .bags=>5 | .masks=>6 | .pos=>7 | .leaf=>8
def Key.read (q : Scalars) : Key→ℕ
  | .start=>q.start | .length=>q.length | .raw=>q.raw | .digits=>q.digits | .width=>q.width
  | .bags=>q.bags | .masks=>q.masks | .pos=>q.pos | .leaf=>q.leaf
def Key.put (q : Scalars) (v : ℕ) : Key→Scalars
  | .start=>{q with start:=v} | .length=>{q with length:=v} | .raw=>{q with raw:=v}
  | .digits=>{q with digits:=v} | .width=>{q with width:=v} | .bags=>{q with bags:=v}
  | .masks=>{q with masks:=v} | .pos=>{q with pos:=v} | .leaf=>{q with leaf:=v}

def vals (q : Scalars) : Fin 12→ℕ:=![q.start,q.length,q.raw,q.digits,q.width,q.bags,q.masks,q.pos,q.leaf,0,0,0]
def small (q : Scalars) (os : List Z) : Store Z 12:=⟨vals q,os⟩

theorem inspect_ (q : Scalars) (k : Key) : vals q k.reg=k.read q:=by cases k <;> rfl
theorem at_reg (q : Scalars) (os : List Z) (k : Key) : (small q os).reg k.reg=k.read q:=inspect_ ..
theorem altered (q : Scalars) (os : List Z) (k : Key) (n : ℕ) :
    (small q os).set k.reg n=small (k.put q n) os:=by
  apply Store.extensional
  · intro i;cases k <;> fin_cases i <;> simp [small,vals,Key.reg,Key.put,Store.set,update]
  · rfl
theorem extern (k : Key) : k.reg≠11:=by cases k <;> decide
theorem different {i j : Key} (h : i≠j) : i.reg≠j.reg:=by cases i <;> cases j <;> first | decide | exact (h rfl).elim

inductive Op where
  | add (k : Key) (amount : ℕ)
  | zero (k : Key)
  | copy (x y : Key) (disjoint : x≠y)

def Op.stmt : Op→Stmt Z 12
  | .add k d=>advance k.reg d | .zero k=>clear k.reg | .copy x y _=>copyAdd x.reg y.reg 11
def Op.next (q : Scalars) : Op→Scalars
  | .add k d=>k.put q (k.read q+d) | .zero k=>k.put q 0 | .copy x y _=>y.put q (y.read q+x.read q)
def Op.fee (q : Scalars) : Op→ℕ
  | .add _ d=>d+1 | .zero k=>2*k.read q+1 | .copy x _ _=>7*x.read q+2

theorem Op.actual (o : Op) (q : Scalars) (os : List Z) :
    Does o.stmt (small q os) (o.fee q) (small (o.next q) os):=by
  cases o with
  | add k d=>
    have e:=advanced (small q os) k.reg d
    simpa only [at_reg,altered] using e
  | zero k=>
    have e:=cleared (small q os) k.reg
    simpa only [at_reg,altered] using e
  | copy x y sep=>
    have e:=copied (small q os) x.reg y.reg 11 (different sep) (extern x) (extern y) rfl
    simpa only [at_reg,altered] using e

def batch : List Op→Stmt Z 12 | []=>.skip | o::os=>.seq o.stmt (batch os)
def applyOps (q : Scalars) : List Op→Scalars | []=>q | o::ops=>applyOps (o.next q) ops
def expense (q : Scalars) : List Op→ℕ | []=>1 | o::ops=>o.fee q+expense (o.next q) ops

theorem batch_run (ops : List Op) (q : Scalars) (os : List Z) :
    Does (batch ops) (small q os) (expense q ops) (small (applyOps q ops) os):=by
  induction ops generalizing q with
  | nil=>exact Does.skip _
  | cons o l ih=>exact Does.seq (o.actual q os) (ih _)

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner.batch_run
