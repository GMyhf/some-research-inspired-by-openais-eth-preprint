import Paper7.WordMultiTapeParentCalls

/-! Two persistent register banks share an append tape. A program run
in either bank preserves all heads of the other bank exactly. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Call

def saved (v : Fin h→ℕ) (i : Fin (k+h+1)):=((localBank k h).lookup i).elim 0 v

theorem represented_full (s : Store Z k) (v : Fin h→ℕ) :
    pack s.reg (⟨v,s.out⟩:Store Z h)=Placement.fill (parentBank k h) (saved (k:=k) v) s := by
  ext i
  · by_cases low : i.val<k
    · have no : (localBank k h).lookup i=none:=by simp [localBank,Nat.not_le.mpr low]
      simp [pack,Placement.fill,no,backing,parentBank,MultiTape.Placement.Layout.prefix,low]
    · have no : (parentBank k h).lookup i=none:=by simp [parentBank,MultiTape.Placement.Layout.prefix,low]
      cases e:(localBank k h).lookup i <;> simp [pack,Placement.fill,e,no,backing,low,saved]
  · rfl

theorem preserve_child {c : Stmt Z k} {s t : Store Z k} (v : Fin h→ℕ) (ran : Does c s n t) :
    Does (Placement.rename (parentBank k h) c) (pack s.reg (⟨v,s.out⟩:Store Z h)) n (pack t.reg (⟨v,t.out⟩:Store Z h)) := by
  rw [represented_full,represented_full]
  exact Placement.exact ran _ _

theorem all_zero (k h : ℕ) (out : List Z) :
    pack (fun _ : Fin k=>0) (emptyStore (h:=h) out)=(⟨fun _=>0,out⟩:Store Z (k+h+1)) := by
  rw [show pack (fun _ : Fin k=>0) (emptyStore (h:=h) out)=Placement.fill (parentBank k h) (fun _=>0) (⟨fun _=>0,out⟩:Store Z k) from represented (⟨fun _=>0,out⟩:Store Z k) h]
  ext i
  · change ((parentBank k h).lookup i).elim 0 (fun _=>0)=0
    cases (parentBank k h).lookup i <;> rfl
  · rfl

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Call
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Call.preserve_child
