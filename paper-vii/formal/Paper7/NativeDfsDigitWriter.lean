import Paper7.NativeDfsAddressDigits

noncomputable section
namespace Paper7.NativeDfsBudget.Bank
open NativePhysicalSlots NativePhysicalSlots.File NativePhysicalSlots.Stream NativeDfsSchedule
open Hardware WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBarePhysicalField PermissionBareRecordRelation

def binaryOf (b u w:Term k) (x:PermissionBarePhysicalField.Field k):Plan k:=select_ x.test (word b.up u.up w.up index)
theorem binary_of (b u w:Term k) (x:PermissionBarePhysicalField.Field k) (U:ℕ) (v:Fin k→ℕ) (m:ℤ→Bool) (C z:ℕ)
    (data:Exact x v m C z) (powers:Powers m (b.eval v) (u.eval v) C)
    (size_:w.eval v≤U) (space:w.eval v≤u.eval v) (small:z<U) (limit:z≤u.eval v) (fits:z<2^w.eval v):
    text_ U m C (binaryOf b u w x) v=(BitStream.low (w.eval v) z []).reverse:=by
  apply (selected_ _ _ _ _ _ _ _ small (fun j _=>data.2 j)).trans
  have hs:=word_ b.up u.up w.up index U (extend v z) m C
  simp only [Term.lifted,index_value] at hs
  exact (hs powers size_ space limit fits).trans (UniversalGenerator.big_list _ _ fits).symm

def writeDigit (b u w Q j:Term k):Plan k:=binaryOf b u w (modeCell Q j)

theorem source_digit_general (b u w Q J:Term k) (U:ℕ) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) {ws:List ℕ} {t:Slot} {ss:List Slot}
    (ok:Fits (Q.eval v) ws (t::ss)) (rep:Represents (Q.eval v) ws (t::ss) m) (cap:size (Q.eval v)≤C)
    (done_:ss.length=ws.length) (j:Fin ss.length) (ptr:J.eval v=j.val) (power:Powers m (b.eval v) (u.eval v) C)
    (bytes:w.eval v≤U) (lim:w.eval v≤u.eval v) (qU:Q.eval v≤U) (qu:Q.eval v≤u.eval v) (wide:Q.eval v≤2^w.eval v ∨ (digits ss).reverse[j.val]'(by simp [digits])<2^w.eval v):
    text_ U m C (writeDigit b u w Q J) v=
      (BitStream.low (w.eval v) ((digits ss).reverse[j.val]'(by simp [digits])) []).reverse:=by
  let s:=ss.reverse[j.val]'(by simp)
  have hs:s.cursor<Q.eval v:=(ok.2.2.2 s (List.mem_cons_of_mem _ (List.mem_reverse.mp (List.getElem_mem (l:=ss.reverse) (by simp:j.val<ss.reverse.length))))).2.2
  have small:(digits ss).reverse[j.val]'(by simp [digits])<Q.eval v:=by
    simp only [digits,←List.map_reverse,List.getElem_map];exact (Nat.sub_le s.cursor 1).trans_lt hs
  exact binary_of _ _ _ _ _ _ _ _ _ (current_digit Q J v m C ok rep cap done_ j ptr) power bytes lim (small.trans_le qU) (small.le.trans qu) (wide.elim (fun h=>small.trans_le h) id)
theorem source_digit (b u w Q J:Term k) (U:ℕ) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) {ws:List ℕ} {t:Slot} {ss:List Slot}
    (ok:Fits (Q.eval v) ws (t::ss)) (rep:Represents (Q.eval v) ws (t::ss) m) (cap:size (Q.eval v)≤C)
    (done_:ss.length=ws.length) (j:Fin ss.length) (ptr:J.eval v=j.val) (power:Powers m (b.eval v) (u.eval v) C)
    (bytes:w.eval v≤U) (lim:w.eval v≤u.eval v) (qU:Q.eval v≤U) (qu:Q.eval v≤u.eval v) (wide:Q.eval v≤2^w.eval v):
    text_ U m C (writeDigit b u w Q J) v=
      (BitStream.low (w.eval v) ((digits ss).reverse[j.val]'(by simp [digits])) []).reverse:=
  source_digit_general b u w Q J U v m C ok rep cap done_ j ptr power bytes lim qU qu (Or.inl wide)
end Paper7.NativeDfsBudget.Bank
#print axioms Paper7.NativeDfsBudget.Bank.source_digit
