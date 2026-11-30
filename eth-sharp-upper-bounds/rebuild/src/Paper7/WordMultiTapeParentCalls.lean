import Paper7.WordMultiTapeCounterCalls

/-! Between kernel calls the parent can execute its own register program.
All local kernel tapes remain zero and the append stream stays physical. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Call

def parentBank (k h : ℕ) : MultiTape.Placement.Layout k (k+h+1):=.prefix (by omega)

theorem represented (s : Store Z k) (h : ℕ) :
    pack s.reg (emptyStore (h := h) s.out)=Placement.fill (parentBank k h) (fun _=>0) s := by
  ext i
  · by_cases low : i.val<k
    · have unused : (localBank k h).lookup i=none:=by simp [localBank,Nat.not_le.mpr low]
      simp [pack,Placement.fill,unused,backing,parentBank,MultiTape.Placement.Layout.prefix,low]
    · have right : (parentBank k h).lookup i=none:=by simp [parentBank,MultiTape.Placement.Layout.prefix,low]
      cases e:(localBank k h).lookup i <;> simp [pack,Placement.fill,e,right,backing,low,emptyStore]
  · rfl

theorem parent_run (h : ℕ) {c : Stmt Z k} {s t : Store Z k} (exec : Does c s f t) :
    Does (Placement.rename (parentBank k h) c) (pack s.reg (emptyStore s.out)) f (pack t.reg (emptyStore t.out)) := by
  rw [represented,represented]
  exact Placement.exact exec _ _

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Call
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Call.parent_run
