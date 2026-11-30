import Paper7.WordMultiTapeFormulaTemplate

/-! An assignment writes its Boolean result into an ordinary lower
memory cell. Intermediate computation is confined to the separate
scratch stack. This applies compositionally to length-indexed batches. -/
namespace Paper7.WordSimulation.MultiTape.BooleanTree
open Interpreter CounterCode.Stmt.Emitter

structure Assignment where
  dst : ℕ
  expr : Expr

def Assignment.put (s : ℤ→Bool) (a : Assignment):=Function.update s (a.dst:ℤ) (a.expr.value s)
def Assignment.emit (t : ℕ) (a : Assignment):=a.expr.emit t++[copyRow t a.dst]
def Assignment.valid (t : ℕ) (a : Assignment):=a.dst<t ∧ a.expr.above t
def agree (u : ℕ) (s t : ℤ→Bool):=∀i<u,s (i:ℕ)=t i

theorem Assignment.real (a : Assignment) (t : ℕ) (m n : ℤ→Bool) (base : agree t m n) (valid : a.valid t) :
    agree t (rows 0 m (a.emit t)) (a.put n):=by
  let temp:=rows 0 m (a.expr.emit t)
  have bit : temp t=a.expr.value n:=(a.expr.real m t valid.2).trans (a.expr.congr_mem m n t valid.2 base)
  intro i hi
  rw [Assignment.emit,Flat.rows_append]
  by_cases dest:i=a.dst
  · subst i
    have final:=finish temp (copyRow t a.dst)
    simp only [copyRow,Flat.mask_value] at final
    exact final.trans (bit.trans (by simp [Assignment.put]))
  · have dis : (i:ℤ)≠(a.dst:ℤ):=by exact_mod_cast dest
    have saved : temp i=n i:=(Flat.unchanged m t (a.expr.emit t) (a.expr.writes t) i hi).trans (base i hi)
    change rows 0 temp [copyRow t a.dst] i=a.put n i
    simpa [rows,copyRow,writeRow,Assignment.put,Function.update_apply,dis] using saved

def effects (as_ : List Assignment) (s : ℤ→Bool):=as_.foldl Assignment.put s
def stream (as_ : List Assignment) (t : ℕ):=as_.flatMap (fun a=>a.emit t)

theorem compiled_stream (as_ : List Assignment) (u : ℕ) (m n : ℤ→Bool) (old : agree u m n)
    (safe : ∀a∈as_,a.valid u) : agree u (rows 0 m (stream as_ u)) (effects as_ n):=by
  induction as_ generalizing m n with
  | nil=>exact old
  | cons a as_ ih=>
    change agree u (rows 0 m (a.emit u++stream as_ u)) (effects as_ (a.put n))
    rw [Flat.rows_append];exact ih _ _ (a.real _ _ _ old (safe _ List.mem_cons_self)) (fun a h=>safe a (List.mem_cons_of_mem _ h))

theorem Assignment.bounded (a : Assignment) (t H : ℕ) (valid : a.valid t) (room : a.expr.space≤H) :
    Flat.Inside (t+H) (a.emit t):=by
  intro r hr;rcases List.mem_append.mp hr with old|last
  · exact Flat.extend_inside (Nat.add_le_add_left room t) (a.expr.inside t valid.2) _ old
  · obtain rfl:=List.mem_singleton.mp last
    change t<t+H ∧ t<t+H ∧ a.dst<t+H;have:=a.expr.pos;have:=valid.1;omega

inductive Schema : ℕ→Type where
  | empty : Schema k
  | set (dst : Term k) (expr : Formula k) : Schema k
  | seq (a b : Schema k) : Schema k
  | each (n : Term k) (body : Schema (k+1)) : Schema k
  | local_ (x : Term k) (body : Schema (k+1)) : Schema k
  | branch (x y : Term k) (yes no : Schema k) : Schema k

def Schema.tasks : {k : ℕ}→Schema k→(Fin k→ℕ)→List Assignment
  | _,.empty,_=>[]
  | _,.set x f,v=>[⟨x.eval v,f.tree v⟩]
  | _,.seq a b,v=>a.tasks v++b.tasks v
  | _,.each n body,v=>(List.range (n.eval v)).flatMap (fun j=>body.tasks (extend v j))
  | _,.local_ x body,v=>body.tasks (extend v (x.eval v))
  | _,.branch x y a b,v=>if x.eval v=y.eval v then a.tasks v else b.tasks v

def Schema.compile : {k : ℕ}→Schema k→Term k→Family k
  | _,.empty,_=>.empty
  | _,.set x f,t=>.seq (f.source t) (.gate t t x (Flat.mask (fun b _=>b)))
  | _,.seq a b,t=>.seq (a.compile t) (b.compile t)
  | _,.each n body,t=>.each n (body.compile t.up)
  | _,.local_ x body,t=>.local_ x (body.compile t.up)
  | _,.branch x y a b,t=>.branch x y (a.compile t) (b.compile t)

theorem Schema.emits (c : Schema k) (v : Fin k→ℕ) (t : Term k) :
    (c.compile t).rows v=stream (c.tasks v) (t.eval v):=by
  induction c with
  | empty=>rfl
  | set x f=>simp only [compile,Family.rows,Formula.compiled,tasks,stream,List.flatMap_cons,List.flatMap_nil,List.append_nil,Assignment.emit,copyRow]
  | seq a b ia ib=>simp only [compile,Family.rows,ia,ib,tasks,stream,List.flatMap_append]
  | each n b ih=>simp only [compile,Family.rows,ih,Term.lifted,tasks,stream,List.flatMap_assoc]
  | local_ x b ih=>simp only [compile,Family.rows,ih,Term.lifted,tasks]
  | branch x y a b ia ib=>simp only [compile,Family.rows,ia,ib,tasks];split <;> rfl

def Schema.height : {k : ℕ}→Schema k→ℕ
  | _,.empty=>0 | _,.set _ f=>f.height
  | _,.seq a b | _,.branch _ _ a b=>max a.height b.height
  | _,.each _ b | _,.local_ _ b=>b.height

theorem Schema.bounded (c : Schema k) (v : Fin k→ℕ) : ∀a∈c.tasks v,a.expr.space≤c.height:=by
  induction c with
  | empty=>simp [tasks]
  | set dst f=>intro a h;obtain rfl:=List.mem_singleton.mp h;exact f.bounded v
  | seq a b ia ib=>
    intro x h;rcases List.mem_append.mp h with l|r
    · exact (ia v _ l).trans (Nat.le_max_left ..)
    · exact (ib v _ r).trans (Nat.le_max_right ..)
  | each n body ih=>intro a h;rcases List.mem_flatMap.mp h with ⟨j,_,inside⟩;exact ih _ a inside
  | local_ x b ih=>exact ih _
  | branch x y a b ia ib=>
    intro z h;simp only [tasks] at h;split at h
    · exact (ia v _ h).trans (Nat.le_max_left ..)
    · exact (ib v _ h).trans (Nat.le_max_right ..)

end Paper7.WordSimulation.MultiTape.BooleanTree
#print axioms Paper7.WordSimulation.MultiTape.BooleanTree.Schema.emits
