import Paper7.NativeDfsControlRunning
import Paper7.NativeDfsControlOutput

/-! The same transition advances the suspended ordinary machine,
tests its real table entry and exposes both tracks of its return file.
The separate return area cannot overwrite the saved configuration
or the other live frames. -/
namespace Paper7.NativeDfsControl.Slice
open WordSimulation.MultiTape UniformTableau CounterCode.Stmt.Emitter Interpreter Flat
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

def pulse (M:Machine q k 2) (o:Fin k) (a R d K:Term h):Family h:=
  .seq (machineStep M a (window (.constant 0) R)) (extract q a R d K o)

theorem pulsed (M:Machine q k 2) (o:Fin k) (a R d K:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (C:Config q k 2)
    (low:0<d.eval v) (room:d.eval v+2*K.eval v≤a.eval v) (width:K.eval v≤R.eval v+1)
    (old:content (a.eval v) ((window (.constant 0) R).eval v) m (-(R.eval v:ℤ)) C)
    (before_:Visible (-(R.eval v:ℤ)) ((window (.constant 0) R).eval v) C)
    (after_:Visible (-(R.eval v:ℤ)) ((window (.constant 0) R).eval v) (step M C)):
    let out:=rows 0 m ((pulse M o a R d K).rows v);let S:=step M C
    content (a.eval v) ((window (.constant 0) R).eval v) out (-(R.eval v:ℤ)) S ∧
    out 0=M.table[code (read S)].isNone ∧
    (∀i:Fin (K.eval v),out (d.eval v+i.val:ℕ)=S.tape o i.val 0 ∧ out (d.eval v+K.eval v+i.val:ℕ)=S.tape o i.val 1) ∧
    ∀j:ℕ,0 < j → j < a.eval v → (j < d.eval v ∨ d.eval v+2*K.eval v ≤ j) → out j=m j:=by
  let W:=window (.constant 0) R;let A:=a.eval v
  let mid:=rows 0 m ((machineStep M a W).rows v)
  have run_:=execution M a W v m (-(R.eval v:ℤ)) C (by omega) old before_ after_
  have copy_:=extracted a R d K o v mid (step M C) run_.1 width room
  dsimp only;simp only [pulse,Family.rows,rows_append]
  refine ⟨fun c=>?_,(copy_.2 0 (Or.inl low)).trans run_.2.1,copy_.1,?_⟩
  · have ub:a.eval v≤loc (a.eval v) (W.eval v) c:=Nat.le_add_right ..
    exact (copy_.2 _ (Or.inr (room.trans ub))).trans (run_.1 c)
  · intro j pos early away;exact (copy_.2 j away).trans (run_.2.2 j pos early)
end Paper7.NativeDfsControl.Slice
#print axioms Paper7.NativeDfsControl.Slice.pulsed
