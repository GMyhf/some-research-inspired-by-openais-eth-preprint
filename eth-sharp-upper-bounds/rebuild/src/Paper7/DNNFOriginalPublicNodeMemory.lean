import Paper7.DNNFOriginalPublicNodeStack
import Paper7.WordMultiTapeCuboidMemory
import Paper7.WordMultiTapeFormulaYield

/-! Earlier stack cells are actual memory addresses. Reads above the last
level are compiled as false, so popping never reaches the next time slice. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Memory
open WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter UniformTableau
open Formula

def inc (x : Term d):=x.plus (.constant 1)
def dec (x : Term d):=x.minus (.constant 1)
def zero : Term d:=.constant 0
def width (N : Term d):=inc N
def levels (N : Term d):=inc (width N)
def addr (b N t h j : ℕ):=Cuboid.index b (N+2) (N+1) t h j
def model (old : ℤ→Bool) (b N : ℕ) (f : ℕ→Bool):=
  Cuboid.view old b (N+2) (N+1) (fun t h j=>lane (history f t) h j)

theorem read_cell (old : ℤ→Bool) (b N : ℕ) (f : ℕ→Bool) (t h j : ℕ) (hh : h<N+2) (hj : j<N+1) :
    model old b N f (addr b N t h j)=lane (history f t) h j:=Cuboid.view_cell old b (N+2) (N+1) _ t h j hh hj

def previous (b N t h j : Term d) : Formula d:=
  .branch (h.minus (width N)) zero (.bit (Cuboid.operand b (levels N) (width N) t h j)) (.fixed false)

theorem old_bit (b N t h j : Term d) (v : Fin d→ℕ) (old : ℤ→Bool) (f : ℕ→Bool) (di dj : ℕ)
    (ht : t.eval v≤N.eval v) (hj : j.eval v<N.eval v+1) :
    (previous b N t h j).Yields v (model old (b.eval v) (N.eval v) f) (addr (b.eval v) (N.eval v) (t.eval v+1) di dj)
      (lane (history f (t.eval v)) (h.eval v) (j.eval v)):=by
  apply branch_yields
  · intro test
    change h.eval v-(N.eval v+1)=0 at test
    have hh : h.eval v<N.eval v+2:=by omega
    apply bit_yields
    · rw [Cuboid.operand_value]
      exact Cuboid.before_next _ _ _ _ _ _ _ _ hh hj
    · rw [Cuboid.operand_value]
      exact read_cell old _ _ f _ _ _ hh hj
  · intro test
    change h.eval v-(N.eval v+1)≠0 at test
    cases nh : h.eval v with
    | zero=>omega
    | succ k=>
      rw [beyond f _ k _ (by omega)]
      exact fixed_yields .. 

def init (h j : Term d) : Formula d:=.branch h zero (.branch j zero (.fixed true) (.fixed false)) (.fixed false)

theorem first (h j : Term d) (v : Fin d→ℕ) (mem : ℤ→Bool) (dst : ℕ) :
    (init h j).Yields v mem dst (lane ⟨0,[]⟩ (h.eval v) (j.eval v)):=by
  rw [initial_lane]
  apply branch_yields
  · intro eq_;change h.eval v=0 at eq_
    rw [if_pos eq_]
    apply branch_yields
    · intro e;change j.eval v=0 at e
      rw [e];exact fixed_yields ..
    · intro e;change j.eval v≠0 at e
      rw [decide_eq_false (Ne.symm e)];exact fixed_yields ..
  · intro ne;change h.eval v≠0 at ne
    rw [if_neg ne];exact fixed_yields ..

def pop (b N t h j : Term d) : Formula d:=
  .branch h zero (previous b N t zero j) (previous b N t (inc h) j)
def push (b N t h j : Term d) : Formula d:=
  .branch h zero (.branch j zero (.fixed false) (previous b N t zero (dec j))) (previous b N t (dec h) j)

theorem pop_value (b N t h j : Term d) (v : Fin d→ℕ) (old : ℤ→Bool) (f : ℕ→Bool) (di dj : ℕ)
    (ht : t.eval v≤N.eval v) (hj : j.eval v<N.eval v+1) :
    (pop b N t h j).Yields v (model old (b.eval v) (N.eval v) f) (addr (b.eval v) (N.eval v) (t.eval v+1) di dj)
      (if h.eval v=0 then lane (history f (t.eval v)) 0 (j.eval v) else lane (history f (t.eval v)) (h.eval v+1) (j.eval v)):=by
  apply branch_yields
  · intro eq_;change h.eval v=0 at eq_;rw [if_pos eq_];exact old_bit b N t zero j v old f di dj ht hj
  · intro ne;change h.eval v≠0 at ne;rw [if_neg ne];exact old_bit b N t (inc h) j v old f di dj ht hj

theorem push_value (b N t h j : Term d) (v : Fin d→ℕ) (old : ℤ→Bool) (f : ℕ→Bool) (di dj : ℕ)
    (ht : t.eval v≤N.eval v) (hj : j.eval v<N.eval v+1) :
    (push b N t h j).Yields v (model old (b.eval v) (N.eval v) f) (addr (b.eval v) (N.eval v) (t.eval v+1) di dj)
      (if h.eval v=0 then (if j.eval v=0 then false else lane (history f (t.eval v)) 0 (j.eval v-1))
       else lane (history f (t.eval v)) (h.eval v-1) (j.eval v)):=by
  apply branch_yields
  · intro eq_;change h.eval v=0 at eq_;rw [if_pos eq_]
    apply branch_yields
    · intro e;change j.eval v=0 at e;rw [if_pos e];exact fixed_yields ..
    · intro e;change j.eval v≠0 at e;rw [if_neg e]
      apply old_bit b N t zero (dec j) v old f di dj ht
      change j.eval v-1<N.eval v+1;omega
  · intro ne;change h.eval v≠0 at ne;rw [if_neg ne];exact old_bit b N t (dec h) j v old f di dj ht hj

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Memory
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Memory.push_value
