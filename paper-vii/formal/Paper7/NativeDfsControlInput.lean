import Paper7.NativeDfsControlSlice
import Paper7.WordMultiTapeTableauBinary
import Paper7.CircuitLanguageTapeLayout
import Paper7.CircuitLanguageResiduePlacement
import Paper7.NativeBinaryView

/-! Seed a suspended submachine from the standard byte file it was
actually given. The caller's region may contain other live frames.
Only the input bits are copied. Presence and origin heads are written
by the fixed binary-input schema. -/
namespace Paper7.NativeDfsControl.Slice
open WordSimulation.MultiTape UniformTableau BooleanTree CounterCode.Stmt.Emitter Interpreter Flat
open CircuitLanguages.Preparation ReductionLanguages NativeBinary

def binarySeed (D:Decider) (n R:Term h):Family h:=
  let W:=window (.constant 0) R
  (initialColumns D.control D.k n R W).compile (n.plus (cellCount D.q D.k 2 W))

theorem binary_seed (D:Decider) (n R:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (x:Fin (n.eval v)→Bool)
    (bits:∀i,m i.val=x i):content (n.eval v) ((window (.constant 0) R).eval v)
      (rows 0 m ((binarySeed D n R).rows v)) (-(R.eval v:ℤ)) (D.initial ⟨n.eval v,x⟩):=by
  let A:=n.eval v;let W:=window (.constant 0) R;let S:=D.initial ⟨n.eval v,x⟩
  let ref_:=model D.machine S (-(R.eval v:ℤ)) x (W.eval v)
  let F:=initialColumns D.control D.k n R W
  have checks:=UniformTableau.checked_input D.machine D.control n R W v x
  have order_:(F.tasks v).map Assignment.dst=List.range' A (count D.q D.k 2 (W.eval v)):=column_destinations ..
  have size_:(F.tasks v).length=count D.q D.k 2 (W.eval v):=by
    simpa only [List.length_map,List.length_range'] using congrArg List.length order_
  have original:agree A m ref_:=fun i hi=>(bits ⟨i,hi⟩).trans (indexed D.machine S (-(R.eval v:ℤ)) x (W.eval v) (.inl ⟨i,hi⟩)).symm
  have written:=fresh_memory F v (n.plus (cellCount D.q D.k 2 W)) m ref_ A (by rwa [size_])
    (fun b hb=>(checks b hb).1) (fun b hb=>(checks b hb).2) original (by
      rw [size_];change A+count D.q D.k 2 (W.eval v)≤A+(cellCount D.q D.k 2 W).eval v;rw [cell_count])
  intro c;have bound:=col_lt A (W.eval v) c
  rw [←size_] at bound;apply (written _ bound).trans
  simpa only [rowBase,Nat.zero_mul,Nat.add_zero,run] using col_model D.machine S (-(R.eval v:ℤ)) x (W.eval v) 0 c

def placedSeed (D:Decider) (src a n R:Term h):Family h:=
  .seq (copyTemplate n src a) (ResiduePlacement.shift (binarySeed D n R) a)

theorem placed_seed (D:Decider) (src a n R:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (x:Fin (n.eval v)→Bool)
    (free:src.eval v+n.eval v≤a.eval v) (bits:∀i:Fin (n.eval v),m (src.eval v+i.val:ℕ)=x i):
    let out:=rows 0 m ((placedSeed D src a n R).rows v)
    (∀j:ℕ,j<a.eval v → out j=m j) ∧ content (a.eval v+n.eval v) ((window (.constant 0) R).eval v)
      out (-(R.eval v:ℤ)) (D.initial ⟨n.eval v,x⟩):=by
  let A:=a.eval v;let N:=n.eval v;let W:=(window (.constant 0) R).eval v
  let mid:=rows 0 m (copyRows N (src.eval v) A)
  have copied:view mid A N=List.ofFn x:=by
    rw [show view mid A N=view m (src.eval v) N from copy_value N (src.eval v) A m (Or.inl free),view_ofFn]
    exact congrArg List.ofFn (funext bits)
  have source (i:Fin N):ResiduePlacement.suffix A mid i.val=x i:=by
    rw [ResiduePlacement.suffix,←Nat.cast_add];exact view_field mid A N x copied i
  have init:=binary_seed D n R v (ResiduePlacement.suffix A mid) x source
  have moved:=ResiduePlacement.computed (binarySeed D n R) a v mid
  dsimp only;simp only [placedSeed,Family.rows,rows_append,copy_template]
  refine ⟨fun j hj=>(moved.2 j hj).trans (copy_other N (src.eval v) A j m (Or.inl hj)),?_⟩
  intro c
  have eq_:loc (A+N) W c=A+loc N W c:=by unfold loc;omega
  rw [eq_];exact (moved.1 _).trans (init c)
end Paper7.NativeDfsControl.Slice
#print axioms Paper7.NativeDfsControl.Slice.placed_seed
