import Paper7.NativeDfsControlSlice
import Paper7.WordMultiTapeScatteredSeed

/-! A paged call writes the callee's initial controls, origin heads
and every tape-track cell from the caller's actual finite byte lanes.
Only one configuration window is created. Earlier frames survive. -/
namespace Paper7.NativeDfsControl.Slice
open WordSimulation.MultiTape UniformTableau BooleanTree CounterCode.Stmt.Emitter Interpreter Flat
open ScatteredInput

def initialRows (q k B:ℕ) (control:Fin q→Bool) (fields:Fin k→Fin B→Option (ScatteredInput.Field (Term h))) (a R:Term h):Schema h:=
  columns q k B a (window (.constant 0) R) (registers control) (cells fields R)
def seed (q k B:ℕ) (control:Fin q→Bool) (fields:Fin k→Fin B→Option (ScatteredInput.Field (Term h))) (a R:Term h):Family h:=
  (initialRows q k B control fields a R).compile (a.plus (cellCount q k B (window (.constant 0) R)))

theorem seeded (M:Machine q k B) (control:Fin q→Bool) (fields:Fin k→Fin B→Option (ScatteredInput.Field (Term h))) (a R:Term h)
    (v:Fin h→ℕ) (m:ℤ→Bool) (bounds:∀i j f,fields i j=some f→(f.values v).valid (a.eval v)):
    let out:=rows 0 m ((seed q k B control fields a R).rows v)
    (∀i:ℕ,i<a.eval v → out i=m i) ∧ content (a.eval v) ((window (.constant 0) R).eval v) out (-(R.eval v:ℤ))
      (state control (evaluated fields v) m):=by
  let A:=a.eval v;let W:=window (.constant 0) R;let bits:=fun i:Fin A=>m i.val
  let S:=state control (evaluated fields v) m;let ref_:=model M S (-(R.eval v:ℤ)) bits (W.eval v)
  let F:=initialRows q k B control fields a R
  have checks:=ScatteredInput.checked_input M control fields a R v bounds m bits (fun _=>rfl)
  have order_: (F.tasks v).map Assignment.dst=List.range' A (count q k B (W.eval v)):=column_destinations .. 
  have size_:(F.tasks v).length=count q k B (W.eval v):=by
    simpa only [List.length_map,List.length_range'] using congrArg List.length order_
  have original:agree A m ref_:=fun i hi=>(indexed M S (-(R.eval v:ℤ)) bits (W.eval v) (.inl ⟨i,hi⟩)).symm
  have written:=fresh_memory F v (a.plus (cellCount q k B W)) m ref_ A (by rwa [size_])
    (fun b hb=>(checks b hb).1) (fun b hb=>(checks b hb).2) original (by
      rw [size_];change A+count q k B (W.eval v)≤A+(cellCount q k B W).eval v;rw [cell_count])
  refine ⟨fun i hi=>(written i (hi.trans_le (Nat.le_add_right ..))).trans (original i hi).symm,?_⟩
  intro c
  have bound:=col_lt A (W.eval v) c
  rw [←size_] at bound
  apply (written _ bound).trans
  simpa only [rowBase,Nat.zero_mul,Nat.add_zero,run] using col_model M S (-(R.eval v:ℤ)) bits (W.eval v) 0 c
end Paper7.NativeDfsControl.Slice
#print axioms Paper7.NativeDfsControl.Slice.seeded
