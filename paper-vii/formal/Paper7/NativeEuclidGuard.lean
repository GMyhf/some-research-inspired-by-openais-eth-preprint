import Paper7.NativeEuclidPrepare
import Paper7.NativeEuclidDepth

namespace Paper7.NativeEuclidRound
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def round (w a dst d:Term h):Family h:=
  .seq (prepare w a dst d) (NativeFamilyGuard.template (active w a dst (work w d)) (flag w d))

theorem computed (w a dst d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (x y:ℕ)
    (xw:x<2^w.eval v) (yw:y<2^w.eval v)
    (space:dst.eval v+w.eval v≤a.eval v) (fit:a.eval v+2*w.eval v≤d.eval v)
    (ax:view m (a.eval v) (w.eval v)=BitStream.low (w.eval v) x [])
    (by_:view m (a.eval v+w.eval v) (w.eval v)=BitStream.low (w.eval v) y []):
    let out:=rows 0 m ((round w a dst d).rows v)
    (∀j:ℕ,j<dst.eval v → out j=m j) ∧
      view out (dst.eval v) (w.eval v)=BitStream.low (w.eval v) (x/y) [] ∧
      view out (a.eval v) (w.eval v)=BitStream.low (w.eval v) (NativeRational.euclidStep (x,y)).1 [] ∧
      view out (a.eval v+w.eval v) (w.eval v)=BitStream.low (w.eval v) (NativeRational.euclidStep (x,y)).2 []:=by
  let now:=rows 0 m ((prepare w a dst d).rows v)
  let F:=active w a dst (work w d)
  have pre:=prepared w a dst d v m x y yw space fit ax by_
  have fv:(flag w d).eval v=d.eval v+w.eval v:=rfl
  have wv:(work w d).eval v=(flag w d).eval v+1:=rfl
  have qseen:=NativeGuardWindow.view_ F (flag w d) v now (dst.eval v) (w.eval v) (by omega)
  have aseen:=NativeGuardWindow.view_ F (flag w d) v now (a.eval v) (w.eval v) (by omega)
  have bseen:=NativeGuardWindow.view_ F (flag w d) v now (a.eval v+w.eval v) (w.eval v) (by omega)
  simp only [round,Family.rows,rows_append]
  by_cases yz:y=0
  · have no:now ((flag w d).eval v)=false:=pre.2.2.2.2.trans (by simp only [yz,ne_eq,not_true_eq_false,decide_false])
    rw [no,if_neg (by decide:¬(false=true))] at qseen aseen bseen
    refine ⟨?_,?_,?_,?_⟩
    · intro j hj
      have h:=NativeGuardWindow.cell F (flag w d) v now j (by omega)
      rw [no,if_neg (by decide:¬(false=true))] at h
      exact h.trans (pre.1 j hj)
    · simpa only [yz,Nat.div_zero] using qseen.trans pre.2.1
    · simpa only [NativeRational.euclidStep,yz,if_true] using aseen.trans pre.2.2.1
    · simpa only [NativeRational.euclidStep,yz,if_true] using bseen.trans pre.2.2.2.1
  · have yes:now ((flag w d).eval v)=true:=pre.2.2.2.2.trans (decide_eq_true yz)
    rw [yes,if_pos rfl] at qseen aseen bseen
    have go:=active_computed w a dst (work w d) v now x y (by omega) xw yw space (by omega)
      pre.2.2.1 pre.2.2.2.1
    refine ⟨?_,qseen.trans go.2.1,?_,?_⟩
    · intro j hj
      have h:=NativeGuardWindow.cell F (flag w d) v now j (by omega)
      rw [yes,if_pos rfl] at h
      exact h.trans ((go.1 j hj).trans (pre.1 j hj))
    · simpa only [NativeRational.euclidStep,if_neg yz] using aseen.trans go.2.2.1
    · simpa only [NativeRational.euclidStep,if_neg yz] using bseen.trans go.2.2.2

end Paper7.NativeEuclidRound
#print axioms Paper7.NativeEuclidRound.computed
