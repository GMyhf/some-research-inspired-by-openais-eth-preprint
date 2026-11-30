import Paper7.WordMultiTapeBooleanTreeRows
import Paper7.WordMultiTapeRowTemplate

/-! A bounded disjunction scans data-dependent coordinate ranges while
reusing one accumulator. The syntax is fixed even as the frame width
and time grow. It compiles to the same physical row template language. -/
namespace Paper7.WordSimulation.MultiTape.BooleanTree
open CounterCode.Stmt.Emitter

inductive Formula : ℕ→Type where
  | bit (a : Term k) : Formula k
  | fixed (b : Bool) : Formula k
  | op (lut : Fin 16) (x y : Formula k) : Formula k
  | any (n : Term k) (body : Formula (k+1)) : Formula k
  | branch (x y : Term k) (yes no : Formula k) : Formula k

def orMask:=Flat.mask (· || ·)
def foldOr (head : Expr) (xs : List Expr):=xs.foldl (Expr.op orMask) head

def Formula.tree : {k : ℕ}→Formula k→(Fin k→ℕ)→Expr
  | _,.bit a,v=>.bit (a.eval v) | _,.fixed b,_=>.fixed b
  | _,.op lut x y,v=>.op lut (x.tree v) (y.tree v)
  | _,.any n body,v=>foldOr (.fixed false) ((List.range (n.eval v)).map (fun i=>body.tree (extend v i)))
  | _,.branch x y a b,v=>if x.eval v=y.eval v then a.tree v else b.tree v

def Formula.height : {k : ℕ}→Formula k→ℕ
  | _,.bit _ | _,.fixed _=>1
  | _,.op _ a b=>max a.height (1+b.height)
  | _,.any _ body=>1+body.height
  | _,.branch _ _ a b=>max a.height b.height

theorem fold_height (head : Expr) (xs : List Expr) (H : ℕ) (start_ : head.space≤H)
    (all_ : ∀x∈xs,1+x.space≤H) : (foldOr head xs).space≤H:=by
  induction xs generalizing head with
  | nil=>exact start_
  | cons x xs ih=>exact ih (.op orMask head x) (max_le start_ (all_ x List.mem_cons_self)) (fun z h=>all_ z (List.mem_cons_of_mem _ h))

theorem Formula.bounded (f : Formula k) (v : Fin k→ℕ) : (f.tree v).space≤f.height:=by
  induction f with
  | bit a=>rfl
  | fixed b=>rfl
  | op o a b ia ib=>exact max_le_max (ia v) (Nat.add_le_add_left (ib v) 1)
  | any n f ih=>
    apply fold_height
    · change 1≤1+f.height;omega
    · intro x hx;rcases List.mem_map.mp hx with ⟨i,_,rfl⟩;exact Nat.add_le_add_left (ih _) 1
  | branch x y a b ia ib=>
    change (if x.eval v=y.eval v then a.tree v else b.tree v).space≤_
    split
    · exact (ia v).trans (Nat.le_max_left ..)
    · exact (ib v).trans (Nat.le_max_right ..)

theorem fold_emit (head : Expr) (xs : List Expr) (t : ℕ) : (foldOr head xs).emit t=
    head.emit t++xs.flatMap (fun e=>e.emit (t+1)++[combineRow t orMask]):=by
  induction xs generalizing head with
  | nil=>simp [foldOr]
  | cons x xs ih=>
    change (foldOr (.op orMask head x) xs).emit t=_
    rw [ih]
    simp only [Expr.emit,List.flatMap_cons,List.append_assoc]

theorem fold_above (head : Expr) (xs : List Expr) (t : ℕ) :
    (foldOr head xs).above t ↔ head.above t ∧ ∀x∈xs,x.above t:=by
  induction xs generalizing head with
  | nil=>simp [foldOr]
  | cons x xs ih=>change (foldOr (.op orMask head x) xs).above t ↔ _;rw [ih];simp [Expr.above,and_assoc]

theorem fold_value (head : Expr) (xs : List Expr) (m : ℤ→Bool) :
    (foldOr head xs).value m=(head.value m || xs.any (fun x=>x.value m)):=by
  induction xs generalizing head with
  | nil=>simp [foldOr]
  | cons x xs ih=>
    change (foldOr (.op orMask head x) xs).value m=_
    rw [ih];simp [Expr.value,orMask,Flat.mask_value,Bool.or_assoc]

def Formula.source : {k : ℕ}→Formula k→Term k→Family k
  | _,.bit i,t=>.gate i i t (Flat.mask (fun b _=>b))
  | _,.fixed b,t=>.gate t t t (Flat.mask (fun _ _=>b))
  | _,.op o x y,t=>.seq (x.source t) (.seq (y.source (t.plus (.constant 1))) (.gate t (t.plus (.constant 1)) t o))
  | _,.any n x,t=>.seq (.gate t t t (Flat.mask (fun _ _=>false)))
    (.each n (.seq (x.source (t.up.plus (.constant 1))) (.gate t.up (t.up.plus (.constant 1)) t.up orMask)))
  | _,.branch x y a b,t=>.branch x y (a.source t) (b.source t)

theorem Formula.compiled (f : Formula k) (v : Fin k→ℕ) (t : Term k) :
    (f.source t).rows v=(f.tree v).emit (t.eval v):=by
  induction f with
  | bit|fixed=>rfl
  | op o a b ia ib=>simp only [source,Family.rows,tree,ia,ib,Expr.emit,Term.plus,Term.eval,Bin.eval,combineRow]
  | any n x ih=>
    simp only [source,Family.rows,tree,fold_emit,ih,Expr.emit,Term.plus,Term.eval,Bin.eval,Term.lifted,List.flatMap_map]
    rfl
  | branch x y a b ia ib=>simp only [source,Family.rows,tree,ia,ib];split <;> rfl

end Paper7.WordSimulation.MultiTape.BooleanTree
#print axioms Paper7.WordSimulation.MultiTape.BooleanTree.Formula.compiled
