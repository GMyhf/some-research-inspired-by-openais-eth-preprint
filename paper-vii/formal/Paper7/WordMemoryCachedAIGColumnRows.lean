import Paper7.WordMemoryCachedAIGAtomicRows

/-! Each emitted instruction is the original signed AND at the original
gate slot. The initial and subsequent layouts resolve the actual cache hit. -/
namespace Paper7.WordSimulation.Bitonic.PublicAIG.Render
open Std Std.Sat MultiTape MultiTape.Flat MultiTape.Interpreter
open MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public

def andRow (base d x y : Term k) (u v : Bool):Family k:=
  .gate (base.plus x) (base.plus y) (base.plus d)
    (mask (fun a b=>xor a u && xor b v))

def columnCore (base a b s : Term k) (first_ : Bool):Family k:=
  .seq (andRow base s a b true false) <|
  .seq (andRow base (offset s 1) a b false true) <|
  .seq (andRow base (offset s 2) s (offset s 1) true true) <|
    if first_ then andRow base (offset s 3) s (offset s 2) true true
    else .seq (andRow base (offset s 3) (s.minus (.constant 1)) (offset s 2) true false)
      (andRow base (offset s 4) s (offset s 3) true true)

def column (w base j : Term k):Family k:=
  let a:=w.minus j
  let b:=(w.plus w).minus j
  .branch j (.constant 0)
    (columnCore base a b (offset (w.plus w) 1) true)
    (columnCore base a b ((w.plus w).plus ((.constant 5:Term k).times j)) false)

theorem column_exact (w base j : Term k) (v : Fin k→ℕ) (p : α→Sig):
    (column w base j).rows v=addressed p (base.eval v) (begin_ (w.eval v) (j.eval v)) (segment (w.eval v) (j.eval v)):=by
  by_cases isZero:j.eval v=0 <;>
    simp [column,Family.rows,Term.times_value,Term.plus,Term.minus,Term.eval,Bin.eval,columnCore,andRow,offset,
      segment,addressed,rowOf,decl,pairA,pairB,pairX,link,finish,begin_,isZero,binaryRow,two_mul,Nat.add_assoc]

def comparator (w L R dst : Term k) (un vn : Bool):Family k:=
  .seq (initial w L R dst un vn) (.each w (column w.up dst.up index))

theorem real_table (w L R dst : Term k) (un vn : Bool) (v : Fin k→ℕ):
    (comparator w L R dst un vn).rows v=
      table (w.eval v) (dst.eval v) (fun j=>source (w.eval v) (L.eval v) (R.eval v) un vn j):=by
  let p:=fun j:Fin (w.eval v+w.eval v)=>source (w.eval v) (L.eval v) (R.eval v) un vn j
  rw [comparator,Family.rows,initial_rows,Family.rows]
  unfold table;congr 1
  apply List.flatMap_congr;intro i _
  rw [column_exact (p:=p),Term.lifted,Term.lifted,index_value]

end Paper7.WordSimulation.Bitonic.PublicAIG.Render
#print axioms Paper7.WordSimulation.Bitonic.PublicAIG.Render.real_table
