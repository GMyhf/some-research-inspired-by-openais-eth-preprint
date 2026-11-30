import Paper7.DNNFOriginalPublicStableTransition

/-! The complete bank difference is an explicitly generated, physically
addressable Boolean row program. Its final slice is compact and itself
has the original sparse-bank format, so another pass may read it. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.StableFilter
open BitStream SourceTape SourceTape.BagSource BagScan
open WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter Formula Origins.Operand Interpreter

def body (X Y b w a q t h j : Term d) : Formula d:=whenEq t zero (.fixed false) (step X Y b w a q (dec t) h j)
def grid (b w a : Term d) : Cuboid.Grid d:=⟨b,inc w,w,inc a⟩
def formula (X Y b w a q : Term d) := body X.up.up.up Y.up.up.up b.up.up.up w.up.up.up a.up.up.up q.up.up.up
  (Cuboid.tick d) (Cuboid.level d) (Cuboid.column d)
def endTerm (b w a : Term d):=b.plus ((inc w).times (w.times (inc a)))
def outputTerm (b w a : Term d):=b.plus (w.times (w.times (inc a)))
def program (X Y b w a q : Term d):=(Cuboid.table (grid b w a) (formula X Y b w a q)).compile (endTerm b w a)

theorem none_bit (j : ℕ) : word (none : Option (Fin m)) j=false:=by cases j <;> rfl

theorem step_value (X Y b w a q t h j : Term d) (v : Fin d→ℕ) (old : ℤ→Bool) (xs ys : List (Fin m))
    (width : a.eval v=addressWidth m) (ht:t.eval v≤w.eval v) (hh:h.eval v<w.eval v) (hj:j.eval v<a.eval v+1)
    (lengthX : xs.length≤w.eval v) (lengthY : ys.length≤q.eval v)
    (oldX : BankAt old (X.eval v) (w.eval v) xs) (oldY : BankAt old (Y.eval v) (q.eval v) ys)
    (low : location (X.eval v) (a.eval v) (w.eval v)≤b.eval v) (high : location (Y.eval v) (a.eval v) (q.eval v)≤b.eval v):
    (body X Y b w a q t h j).Yields v (tape old (b.eval v) (w.eval v) xs ys)
      (pos (b.eval v) (w.eval v) (a.eval v) (t.eval v) (h.eval v) (j.eval v)) (packed (remain xs ys (w.eval v) (t.eval v)) (h.eval v) (j.eval v)):=by
  apply branch_yields
  · intro z;change t.eval v=0 at z
    rw [z,empty_ xs ys _ lengthX];simp only [packed,List.getElem?_nil,none_bit];exact fixed_yields ..
  · intro z;change t.eval v≠0 at z
    have prev_ : (dec t).eval v+1=t.eval v:=by change t.eval v-1+1=t.eval v;omega
    have past:(dec t).eval v<w.eval v:=by omega
    simpa only [prev_] using unit_step X Y b w a q (dec t) h j v old xs ys width past hh hj lengthY oldX oldY low high

theorem bounds (b w a : Term d) (v : Fin d→ℕ) :
    (endTerm b w a).eval v=b.eval v+(w.eval v+1)*(w.eval v*(a.eval v+1)) ∧
    (outputTerm b w a).eval v=b.eval v+w.eval v*(w.eval v*(a.eval v+1)):=by
  simp only [endTerm,outputTerm,inc,Term.plus,Term.eval,Bin.eval,Term.times_value,and_self]

theorem filtered (X Y b w a q : Term d) (v : Fin d→ℕ) (old : ℤ→Bool) (xs ys : List (Fin m))
    (width:a.eval v=addressWidth m) (lengthX:xs.length≤w.eval v) (lengthY:ys.length≤q.eval v)
    (oldX:BankAt old (X.eval v) (w.eval v) xs) (oldY:BankAt old (Y.eval v) (q.eval v) ys)
    (low:location (X.eval v) (a.eval v) (w.eval v)≤b.eval v) (high:location (Y.eval v) (a.eval v) (q.eval v)≤b.eval v):
    let out:=rows 0 old ((program X Y b w a q).rows v)
    BankAt out ((outputTerm b w a).eval v) (w.eval v) (xs.filter (fun x=>decide (x∉ys))) ∧ agree (b.eval v) out old:=by
  let p:=grid b w a
  let target:=tape old (b.eval v) (w.eval v) xs ys
  have seed:agree (b.eval v) old target:=Cuboid.view_before old (b.eval v) (w.eval v) (addressWidth m+1) _
  have filled:=Cuboid.memory p (formula X Y b w a q) v (endTerm b w a) old target (by rw [(bounds b w a v).1];rfl) seed (by
    intro t ht h hh j hj
    let ev:=Cuboid.env v t h j
    obtain ⟨tv,hv,jv⟩:=Cuboid.selections v t h j
    have check_:=step_value X.up.up.up Y.up.up.up b.up.up.up w.up.up.up a.up.up.up q.up.up.up
      (Cuboid.tick d) (Cuboid.level d) (Cuboid.column d) ev old xs ys (by simpa only [ev,Cuboid.raised] using width)
      (by simpa only [ev,Cuboid.raised,tv] using Nat.le_of_lt_succ ht) (by simpa only [ev,Cuboid.raised,hv] using hh)
      (by simpa only [ev,Cuboid.raised,jv] using hj) (by simpa only [ev,Cuboid.raised] using lengthX)
      (by simpa only [ev,Cuboid.raised] using lengthY) (by simpa only [ev,Cuboid.raised] using oldX)
      (by simpa only [ev,Cuboid.raised] using oldY) (by simpa only [ev,Cuboid.raised] using low) (by simpa only [ev,Cuboid.raised] using high)
    simp only [ev,Cuboid.raised,tv,hv,jv] at check_
    have boundJ:j<addressWidth m+1:=width ▸ hj
    have eq_:target (pos (b.eval v) (w.eval v) (a.eval v) t h j)=packed (remain xs ys (w.eval v) t) h j:=by
      rw [width];exact Cuboid.view_cell _ _ _ _ _ _ _ _ hh boundJ
    exact ⟨check_.1,check_.2.trans eq_.symm⟩)
  constructor
  · intro h hh j hj
    have hj':j<a.eval v+1:=width ▸ hj
    have before:=Cuboid.inside (b.eval v) (w.eval v+1) (w.eval v) (a.eval v+1) (w.eval v) h j (Nat.lt_succ_self _) hh hj'
    have atLast:=filled _ before
    have convert_: cell ((outputTerm b w a).eval v) (addressWidth m) h j=pos (b.eval v) (w.eval v) (a.eval v) (w.eval v) h j:=by
      rw [(bounds b w a v).2,←width];rfl
    rw [convert_];apply atLast.trans
    rw [width];have read_:=Cuboid.view_cell old (b.eval v) (w.eval v) (addressWidth m+1) (fun t h j=>packed (remain xs ys (w.eval v) t) h j) (w.eval v) h j hh hj
    simpa only [finish] using read_
  · intro i hi
    have before:i<(p.base.eval v+p.times.eval v*(p.levels.eval v*p.width.eval v)):=hi.trans_le (Nat.le_add_right ..)
    exact (filled i before).trans (seed i hi).symm

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.StableFilter
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.StableFilter.filtered
