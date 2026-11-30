import Paper7.WordMultiTapeFlatBlock

/-! Boolean expressions evaluate into a bounded stack of actual RAM
cells. Left-associated scans reuse their accumulator regardless of how
many data positions are processed. -/
namespace Paper7.WordSimulation.MultiTape.BooleanTree
open Interpreter

inductive Expr where | bit (cell : ℕ) | fixed (value : Bool) | op (lut : Fin 16) (a b : Expr)

def Expr.value (m : ℤ→Bool) : Expr→Bool
  | .bit i=>m i | .fixed b=>b | .op lut a b=>truth lut (a.value m) (b.value m)

def Expr.above (t : ℕ) : Expr→Prop
  | .bit i=>i<t | .fixed _=>True | .op _ a b=>a.above t ∧ b.above t

def Expr.space : Expr→ℕ
  | .bit _ | .fixed _=>1
  | .op _ x y=>max x.space (1+y.space)

def copyRow (x dst : ℕ) : Row:=⟨x,x,dst,Flat.mask (fun b _=>b)⟩
def fixedRow (dst : ℕ) (b : Bool) : Row:=⟨dst,dst,dst,Flat.mask (fun _ _=>b)⟩
def combineRow (t : ℕ) (o : Fin 16) : Row:=⟨t,t+1,t,o⟩

def Expr.emit (t : ℕ) : Expr→List Row
  | .bit i=>[copyRow i t] | .fixed b=>[fixedRow t b]
  | .op lut a b=>a.emit t++(b.emit (t+1)++[combineRow t lut])

theorem Expr.pos (e : Expr) : 0<e.space:=by induction e <;> simp_all [space]

theorem Expr.increase (e : Expr) {u v : ℕ} (le : u≤v) (h : e.above u) : e.above v:=by
  induction e with
  | bit=>exact h.trans_le le
  | fixed=>trivial
  | op _ _ _ a b=>exact ⟨a h.1,b h.2⟩

theorem Expr.congr_mem (e : Expr) (m n : ℤ→Bool) (t : ℕ) (h : e.above t) (agree : ∀i<t,m i=n i) :
    e.value m=e.value n:=by
  induction e with
  | bit i=>exact agree i h
  | fixed=>rfl
  | op o a b ha hb=>simp only [value,ha h.1,hb h.2]

theorem Expr.writes (e : Expr) (t : ℕ) : Flat.Above t (e.emit t):=by
  induction e generalizing t with
  | bit i=>intro r hr;obtain rfl:=List.mem_singleton.mp hr;exact le_rfl
  | fixed b=>intro r hr;obtain rfl:=List.mem_singleton.mp hr;exact le_rfl
  | op o a b ha hb=>
    intro r hr;rcases List.mem_append.mp hr with left|right
    · exact ha t _ left
    · rcases List.mem_append.mp right with mid|last
      · exact (Nat.le_succ _).trans (hb (t+1) _ mid)
      · obtain rfl:=List.mem_singleton.mp last;exact le_rfl

theorem Expr.inside (e : Expr) (t : ℕ) (fit : e.above t) : Flat.Inside (t+e.space) (e.emit t):=by
  induction e generalizing t with
  | bit i=>intro r h;obtain rfl:=List.mem_singleton.mp h;change i<t+1 ∧ i<t+1 ∧ t<t+1;change i<t at fit;omega
  | fixed b=>intro r h;obtain rfl:=List.mem_singleton.mp h;change t<t+1 ∧ t<t+1 ∧ t<t+1;omega
  | op o a b ha hb=>
    have l:=Flat.extend_inside (show t+a.space≤t+max a.space (1+b.space) from Nat.add_le_add_left (Nat.le_max_left ..) t) (ha t fit.1)
    have cap:=Nat.le_max_right a.space (1+b.space)
    have r:=Flat.extend_inside (show t+1+b.space≤t+max a.space (1+b.space) from by omega) (hb (t+1) (b.increase (Nat.le_succ _) fit.2))
    intro u hu;rcases List.mem_append.mp hu with old|new_
    · exact l u old
    · rcases List.mem_append.mp new_ with mid|last
      · exact r u mid
      · obtain rfl:=List.mem_singleton.mp last;change t<t+max _ _ ∧ t+1<t+max _ _ ∧ t<t+max _ _;have:=b.pos;omega

theorem finish (m : ℤ→Bool) (r : Row) : rows 0 m [r] r.dst=truth r.lut (m r.first) (m r.second):=by
  simp [rows,writeRow,Function.update_apply]

theorem Expr.real (e : Expr) (m : ℤ→Bool) (t : ℕ) (fit : e.above t) : rows 0 m (e.emit t) t=e.value m:=by
  induction e generalizing t m with
  | bit i=>simpa [emit,copyRow,Flat.mask_value,value] using finish m (copyRow i t)
  | fixed b=>simpa [emit,fixedRow,Flat.mask_value,value] using finish m (fixedRow t b)
  | op o a b ia ib=>
    let A:=rows 0 m (a.emit t)
    let B:=rows 0 A (b.emit (t+1))
    have left : B t=a.value m:=(Flat.unchanged A (t+1) (b.emit (t+1)) (b.writes _) t (by omega)).trans (ia m t fit.1)
    have right : B (t+1:ℕ)=b.value m:=(ib A (t+1) (b.increase (Nat.le_succ _) fit.2)).trans
      (b.congr_mem A m t fit.2 (fun i h=>Flat.unchanged m t (a.emit t) (a.writes t) i h))
    change rows 0 m (a.emit t++(b.emit (t+1)++[combineRow t o])) t=_
    rw [Flat.rows_append,Flat.rows_append]
    exact (finish B (combineRow t o)).trans (congrArg₂ (truth o) left right)

end Paper7.WordSimulation.MultiTape.BooleanTree
#print axioms Paper7.WordSimulation.MultiTape.BooleanTree.Expr.real
