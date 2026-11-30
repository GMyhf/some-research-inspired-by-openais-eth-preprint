import Paper7.WordMultiTapeFormulaFreshMemory

/-! A batch updates distinct accumulator cells in place. Each right
side may read its own old accumulator and a shared immutable source
prefix. Actual sequential execution equals all the simultaneous updates. -/
namespace Paper7.WordSimulation.MultiTape.BooleanTree
open Interpreter CounterCode.Stmt.Emitter

theorem untouched (as_ : List Assignment) (mem : ℤ→Bool) (i : ℕ) (free : ∀a∈as_,i≠a.dst) :
    effects as_ mem i=mem i:=by
  induction as_ generalizing mem with
  | nil=>rfl
  | cons a as_ ih=>
    change effects as_ (a.put mem) i=_
    rw [ih _ (fun z hz=>free z (List.mem_cons_of_mem _ hz))]
    have ne : (i:ℤ)≠(a.dst:ℤ):=by exact_mod_cast free _ List.mem_cons_self
    simp [Assignment.put,ne]

def LocalAt (a : Assignment) (b : ℕ):=
  ∀m n : ℤ→Bool,agree b m n→m a.dst=n a.dst→a.expr.value m=a.expr.value n

theorem parallel (as_ : List Assignment) (b : ℕ) (old now_ : ℤ→Bool)
    (distinct : (as_.map Assignment.dst).Nodup) (high : ∀a∈as_,b≤a.dst) (local_ : ∀a∈as_,LocalAt a b)
    (inputs : agree b now_ old) (same : ∀a∈as_,now_ a.dst=old a.dst) :
    ∀a∈as_,effects as_ now_ a.dst=a.expr.value old:=by
  induction as_ generalizing now_ with
  | nil=>simp
  | cons a tail ih=>
    have split_:=List.nodup_cons.mp distinct
    have dis (z : Assignment) (mem : z∈tail) : a.dst≠z.dst:=by
      intro e;apply split_.1;rw [e];exact List.mem_map_of_mem mem
    have next : agree b (a.put now_) old:=by
      intro i lower
      have ne : (i:ℤ)≠(a.dst:ℤ):=by have:=high a List.mem_cons_self;exact_mod_cast Nat.ne_of_lt (lower.trans_le this)
      simpa [Assignment.put,ne] using inputs i lower
    have later (z : Assignment) (mem : z∈tail) : a.put now_ z.dst=old z.dst:=by
      have ne : (z.dst:ℤ)≠(a.dst:ℤ):=by exact_mod_cast Ne.symm (dis z mem)
      simpa [Assignment.put,ne] using same z (List.mem_cons_of_mem _ mem)
    have rest:=ih (a.put now_) split_.2 (fun z mem=>high z (List.mem_cons_of_mem _ mem))
      (fun z mem=>local_ z (List.mem_cons_of_mem _ mem)) next later
    intro z live
    rcases List.mem_cons.mp live with rfl|mem
    · change effects tail (z.put now_) z.dst=_
      rw [untouched _ _ _ dis]
      simpa [Assignment.put] using local_ z List.mem_cons_self now_ old inputs (same z List.mem_cons_self)
    · exact rest z mem

theorem assignment_batch (c : Schema k) (v : Fin k→ℕ) (t : Term k) (old : ℤ→Bool) (b : ℕ)
    (distinct : ((c.tasks v).map Assignment.dst).Nodup) (high : ∀a∈c.tasks v,b≤a.dst)
    (local_ : ∀a∈c.tasks v,LocalAt a b) (safe : ∀a∈c.tasks v,a.valid (t.eval v)) :
    (∀a∈c.tasks v,rows 0 old ((c.compile t).rows v) a.dst=a.expr.value old) ∧
      ∀i<t.eval v,(∀a∈c.tasks v,i≠a.dst) → rows 0 old ((c.compile t).rows v) i=old i:=by
  have exec:=compiled_stream (c.tasks v) (t.eval v) old old (fun _ _=>rfl) safe
  have actual:=parallel (c.tasks v) b old old distinct high local_ (fun _ _=>rfl) (fun _ _=>rfl)
  rw [c.emits]
  exact ⟨fun a h=>(exec a.dst (safe a h).1).trans (actual a h),fun i hi clean=>(exec i hi).trans (untouched _ old i clean)⟩

end Paper7.WordSimulation.MultiTape.BooleanTree
#print axioms Paper7.WordSimulation.MultiTape.BooleanTree.assignment_batch
