import Paper7.WordMultiTapeFormulaAssignment
import Paper7.WordMultiTapeRelativePrinter

/-! Topological assignment streams fill a contiguous fresh interval.
Their proof compares each expression with a reference denotation
only on previously established cells. The machine receives no values
for the gates or for future computation states. -/
namespace Paper7.WordSimulation.MultiTape.BooleanTree
open Interpreter CounterCode.Stmt.Emitter

theorem prefix_writes (as_ : List Assignment) (base : ℕ) (s model : ℤ→Bool)
    (addresses : as_.map Assignment.dst=List.range' base as_.length)
    (back : ∀a∈as_,a.expr.above a.dst) (computed : ∀a∈as_,a.expr.value model=model a.dst)
    (initial : agree base s model) : agree (base+as_.length) (effects as_ s) model:=by
  induction as_ generalizing base s with
  | nil=>simpa [effects] using initial
  | cons a as_ ih=>
    have eq:=List.cons.inj addresses
    have hd : a.dst=base:=eq.1
    have inputs:=back a List.mem_cons_self
    have bit:=computed a List.mem_cons_self
    rw [hd] at inputs bit
    have end_ : agree (base+1) (a.put s) model:=by
      intro i hi
      by_cases at_:i=base
      · subst i;have v:=a.expr.congr_mem s model base inputs initial
        change Function.update s (a.dst:ℤ) (a.expr.value s) (base:ℤ)=_
        rw [hd,Function.update_self];exact v.trans bit
      · have old:=initial i (by omega)
        have dis : (i:ℤ)≠(base:ℤ):=by exact_mod_cast at_
        simpa [Assignment.put,hd,dis] using old
    have rest:=ih (base+1) (a.put s) eq.2 (fun x h=>back x (List.mem_cons_of_mem _ h))
      (fun x h=>computed x (List.mem_cons_of_mem _ h)) end_
    simpa only [List.length_cons,show base+(as_.length+1)=base+1+as_.length from by omega] using rest

theorem original_program (c : Schema k) (v : Fin k→ℕ) (t : Term k) (m model : ℤ→Bool) (base : ℕ)
    (addresses : (c.tasks v).map Assignment.dst=List.range' base (c.tasks v).length)
    (back : ∀a∈c.tasks v,a.expr.above a.dst)
    (denote : ∀a∈c.tasks v,a.expr.value model=model a.dst)
    (initial : agree base m model) (end_ : base+(c.tasks v).length≤t.eval v) :
    let rs:=(c.compile t).rows v
    let W:=t.eval v+c.height
    (∀i : Fin W,i.val<base+(c.tasks v).length →
      (RelativeSSA.circuit W (RelativeSSA.layers W rs)).run (fun j=>m j.val) i=model i.val) ∧
      (RelativeSSA.circuit W (RelativeSSA.layers W rs)).gates=1+W*rs.length:=by
  let xs:=c.tasks v
  let T:=t.eval v
  have valid (a : Assignment) (h : a∈xs) : a.valid T:=by
    have member:=List.mem_map_of_mem (f:=Assignment.dst) h
    rw [addresses,List.mem_range'_1] at member
    have hi:a.dst<T:=by dsimp [xs,T] at *;omega
    exact ⟨hi,a.expr.increase hi.le (back a h)⟩
  have inside : Flat.Inside (T+c.height) ((c.compile t).rows v):=by
    rw [c.emits]
    intro r hr
    obtain ⟨a,h,h'⟩:=List.mem_flatMap.mp hr
    exact a.bounded T c.height (valid _ h) (c.bounded v a h) r h'
  have orig:=RelativeSSA.original (T+c.height) ((c.compile t).rows v) m inside
  have physical:=compiled_stream xs T m m (fun _ _=>rfl) valid
  have spec:=prefix_writes xs base m model addresses back denote initial
  refine ⟨?_,RelativeSSA.gate_count ..⟩
  intro i hi
  rw [orig,c.emits]
  exact (physical i.val (hi.trans_le end_)).trans (spec i.val hi)

end Paper7.WordSimulation.MultiTape.BooleanTree
#print axioms Paper7.WordSimulation.MultiTape.BooleanTree.original_program
