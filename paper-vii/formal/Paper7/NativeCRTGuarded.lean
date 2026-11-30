import Paper7.NativeCRTStateRound
import Paper7.NativePrimeFlag
import Paper7.NativeGuardWindow

namespace Paper7.NativeCRTGuarded
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def family (a w q ra:Term k):Family k:=
  .seq (NativePrimeFlag.code q (NativeCRTStateRound.flag a w))
    (NativeFamilyGuard.template (NativeCRTStateRound.family a w q ra) (NativeCRTStateRound.flag a w))

theorem selected (a w q ra:Term k) (v:Fin k→ℕ) (mem:ℤ→Bool) (M X r:ℕ)
    (wp:0<w.eval v) (prime:(q.eval v).Prime) (odd_:q.eval v≠2) (unit_:M%q.eval v≠0)
    (rq:r<q.eval v) (Mpos:0<M) (Xsmall:X<M) (room:M*q.eval v<2^(w.eval v))
    (rf:ra.eval v+w.eval v≤a.eval v)
    (mw:view mem (a.eval v) (w.eval v)=NativeCRTMergeFile.padded (w.eval v) M)
    (xw:view mem (a.eval v+w.eval v) (w.eval v)=NativeCRTMergeFile.padded (w.eval v) X)
    (rw_:view mem (ra.eval v) (w.eval v)=NativeCRTMergeFile.padded (w.eval v) r):
    let out:=rows 0 mem ((family a w q ra).rows v)
    view out (a.eval v) (2*w.eval v)=
      NativeCRTMergeFile.file (w.eval v) (M*q.eval v) (NativeIntegerCRT.merge M X r (q.eval v)) ∧
      ∀j:ℕ,j<a.eval v→ out j=mem j:=by
  let flag:=NativeCRTStateRound.flag a w
  let F:=NativeCRTStateRound.family a w q ra
  let mid:=rows 0 mem ((NativePrimeFlag.code q flag).rows v)
  have at_:flag.eval v=a.eval v+w.eval v+w.eval v:=rfl
  have tag:=NativePrimeFlag.written q flag v mem
  have bit:mid (flag.eval v)=true:=tag.1.trans (decide_eq_true ⟨prime,odd_⟩)
  have mw1:view mid (a.eval v) (w.eval v)=NativeCRTMergeFile.padded (w.eval v) M:=
    (below_view mem mid (flag.eval v) _ _ tag.2 (by omega)).trans mw
  have xw1:view mid (a.eval v+w.eval v) (w.eval v)=NativeCRTMergeFile.padded (w.eval v) X:=
    (below_view mem mid (flag.eval v) _ _ tag.2 (by omega)).trans xw
  have rw1:view mid (ra.eval v) (w.eval v)=NativeCRTMergeFile.padded (w.eval v) r:=
    (below_view mem mid (flag.eval v) _ _ tag.2 (by omega)).trans rw_
  have one:=NativeCRTStateRound.computed a w q ra v mid M X r wp prime unit_ rq Mpos Xsmall room rf mw1 xw1 rw1
  have seen:=NativeGuardWindow.view_ F flag v mid (a.eval v) (2*w.eval v) (by omega)
  rw [bit,if_pos rfl] at seen
  dsimp only
  simp only [family,Family.rows,rows_append]
  refine ⟨seen.trans one.1,?_⟩
  intro j hj
  have h:=NativeGuardWindow.cell F flag v mid j (by omega)
  rw [bit,if_pos rfl] at h
  exact h.trans ((one.2 j hj).trans (tag.2 j (by omega)))

theorem skipped (a w q ra:Term k) (v:Fin k→ℕ) (mem:ℤ→Bool)
    (skip_:¬((q.eval v).Prime ∧ q.eval v≠2)):
    let out:=rows 0 mem ((family a w q ra).rows v)
    view out (a.eval v) (2*w.eval v)=view mem (a.eval v) (2*w.eval v) ∧
      ∀j:ℕ,j<a.eval v→ out j=mem j:=by
  let flag:=NativeCRTStateRound.flag a w
  let F:=NativeCRTStateRound.family a w q ra
  let mid:=rows 0 mem ((NativePrimeFlag.code q flag).rows v)
  have at_:flag.eval v=a.eval v+w.eval v+w.eval v:=rfl
  have tag:=NativePrimeFlag.written q flag v mem
  have bit:mid (flag.eval v)=false:=tag.1.trans (decide_eq_false skip_)
  have seen:=NativeGuardWindow.view_ F flag v mid (a.eval v) (2*w.eval v) (by omega)
  rw [bit,if_neg (by decide:¬(false=true))] at seen
  have old:=below_view mem mid (flag.eval v) (a.eval v) (2*w.eval v) tag.2 (by omega)
  dsimp only
  simp only [family,Family.rows,rows_append]
  refine ⟨seen.trans old,?_⟩
  intro j hj
  have h:=NativeGuardWindow.cell F flag v mid j (by omega)
  rw [bit,if_neg (by decide:¬(false=true))] at h
  exact h.trans (tag.2 j (by omega))

end Paper7.NativeCRTGuarded
#print axioms Paper7.NativeCRTGuarded.selected
#print axioms Paper7.NativeCRTGuarded.skipped
