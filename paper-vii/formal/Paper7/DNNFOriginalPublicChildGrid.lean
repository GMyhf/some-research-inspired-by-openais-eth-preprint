import Paper7.DNNFOriginalPublicChildMemory

import Paper7.WordMultiTapeCuboidReadOnly
/-! The fixed row family evaluates the complete absolute-root stack
for all normalized times, with a real cubic allocated bank. The
source-kind and normalized-field intervals survive this execution. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Absolute.Bank
open WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter Interpreter Formula
open Origins.Memory (zero inc dec addr levels width slab limit)

def atCell (base b N t h j : Term d):Formula d:=.branch t zero (.fixed false) (updated base b N (dec t) h j)
def fields (base b N : Term d):=atCell base.up.up.up b.up.up.up N.up.up.up (Cuboid.tick d) (Cuboid.level d) (Cuboid.column d)
def program (base b N : Term d):=(Cuboid.table (slab b N) (fields base b N)).compile (limit b N)

theorem at_value (base b N t h j : Term d) (v : Fin d→ℕ) (old : ℤ→Bool) (f : ℕ→Arity)
    (src:Source old (base.eval v) (b.eval v) (N.eval v) f) (time:t.eval v≤N.eval v) (col:j.eval v<N.eval v+1):
    (atCell base b N t h j).Yields v (memory old (b.eval v) (N.eval v) f) (addr (b.eval v) (N.eval v) (t.eval v) (h.eval v) (j.eval v))
      (lane f (t.eval v) (h.eval v) (j.eval v)):=by
  apply branch_yields
  · intro p;change t.eval v=0 at p;rw [p,no_lane f 0 _ _ (Nat.zero_le _)];exact fixed_yields ..
  · intro p;change t.eval v≠0 at p
    have pred_:(dec t).eval v=t.eval v-1:=rfl
    have prev:(dec t).eval v<N.eval v:=by rw [pred_];omega
    have pos:(dec t).eval v+1=t.eval v:=by rw [pred_];omega
    simpa only [pos] using step_value base b N (dec t) h j v old f src prev col

theorem calculated (base b N : Term d) (v : Fin d→ℕ) (old : ℤ→Bool) (f : ℕ→Arity)
    (src:Source old (base.eval v) (b.eval v) (N.eval v) f):
    agree ((limit b N).eval v) (rows 0 old ((program base b N).rows v)) (memory old (b.eval v) (N.eval v) f):=by
  have budget:(limit b N).eval v=b.eval v+(N.eval v+1)*((N.eval v+2)*(N.eval v+1)):=by
    simp only [limit,inc,levels,width,Term.plus,Term.eval,Bin.eval,Term.times_value]
  have built:=Cuboid.memory (slab b N) (fields base b N) v (limit b N) old (memory old (b.eval v) (N.eval v) f)
  rw [budget]
  apply built
  · rw [budget];rfl
  · exact Cuboid.view_before old (b.eval v) (N.eval v+2) (N.eval v+1) (lane f) 
  · intro t ht h hh j hj
    let ev:=Cuboid.env v t h j
    obtain ⟨ti,hi,ji⟩:=Cuboid.selections v t h j
    have checked:=at_value base.up.up.up b.up.up.up N.up.up.up (Cuboid.tick d) (Cuboid.level d) (Cuboid.column d) ev old f
      (by simpa only [ev,Cuboid.raised] using src)
      (by rw [show (Cuboid.tick d).eval ev=t from ti,Cuboid.raised];exact Nat.le_of_lt_succ ht)
      (by rw [show (Cuboid.column d).eval ev=j from ji,Cuboid.raised];exact hj)
    simp only [ev,Cuboid.raised,ti,hi,ji] at checked
    refine ⟨checked.1,checked.2.trans ?_⟩
    exact (Cuboid.view_cell old (b.eval v) (N.eval v+2) (N.eval v+1) (lane f) t h j hh hj).symm

theorem stored (base b N : Term d) (v : Fin d→ℕ) (old : ℤ→Bool) (f : ℕ→Arity)
    (src:Source old (base.eval v) (b.eval v) (N.eval v) f):
    let out:=rows 0 old ((program base b N).rows v)
    agree (b.eval v) out old ∧ ∀t≤N.eval v,∀h<N.eval v+2,∀j<N.eval v+1,
      out (addr (b.eval v) (N.eval v) t h j)=lane f t h j:=by
  have full:=calculated base b N v old f src
  have budget:(limit b N).eval v=b.eval v+(N.eval v+1)*((N.eval v+2)*(N.eval v+1)):=by
    simp only [limit,inc,levels,width,Term.plus,Term.eval,Bin.eval,Term.times_value]
  rw [budget] at full
  refine ⟨fun i hi=>(full i (hi.trans_le (Nat.le_add_right ..))).trans ((Cuboid.view_before old (b.eval v) (N.eval v+2) (N.eval v+1) (lane f) i hi).symm),?_⟩
  intro t ht h hh j hj
  exact (full _ (Cuboid.inside (b.eval v) (N.eval v+1) (N.eval v+2) (N.eval v+1) t h j (Nat.lt_succ_of_le ht) hh hj)).trans
    (Cuboid.view_cell old _ _ _ (lane f) t h j hh hj)

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Absolute.Bank
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Absolute.Bank.stored
