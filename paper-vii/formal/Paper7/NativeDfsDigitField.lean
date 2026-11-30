import Paper7.NativeDfsAncestorBank
import Paper7.NativeDfsScheduleRow
import Paper7.NativeDfsOriginalMenu

/-! Read a live cursor from an arbitrary-depth stack row, subtract
one, and recover the original rectangular digit at a terminal stack.
All reads use an actual protected address. -/
noncomputable section
namespace Paper7.NativeDfsBudget.Bank
open NativeDfsSchedule Hardware WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBarePhysicalField PermissionBareRecordRelation

def cursorCell (Q J:Term k):PermissionBarePhysicalField.Field k:=readLine (Micro.F Q J 2 (.constant 0)) (Q.minus (.constant 1))
def modeCell (Q J:Term k):PermissionBarePhysicalField.Field k:=(cursorCell Q J).sub (input (.constant 1))

theorem current_digit (Q J:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) {ws:List ℕ} {s:Slot} {ss:List Slot}
    (ok:Fits (Q.eval v) ws (s::ss)) (rep:Represents (Q.eval v) ws (s::ss) m) (cap:size (Q.eval v)≤C)
    (done_:ss.length=ws.length) (j:Fin ss.length) (ptr:J.eval v=j.val):
    Exact (modeCell Q J) v m C ((digits ss).reverse[j.val]'(by simp [digits])):=by
  let q:=Q.eval v;let a:=ss.reverse[j.val]'(by simp);let base_:=Micro.F Q J 2 (.constant 0)
  have loc:base_.eval v=field q j.val 2 0:=by rw [Micro.F_value,ptr];rfl
  have pos:0<q:=by have ht:=ok.1;change _<q at ht;omega
  have less:a.cursor<q:=(ok.2.2.2 a (List.mem_cons_of_mem _ (List.mem_reverse.mp (List.getElem_mem (l:=ss.reverse) (by simp: j.val<ss.reverse.length))))).2.2
  have ht:j.val+1≤q:=by have h:=ok.1;have jj:=j.isLt;change _<q at h;omega
  have range_:=field_bounds q j.val (2:Fin 3) (show q-1<q by omega)
  have bound:base_.eval v+(q-1)<C:=by
    rw [loc];have e:=range_.2.trans_le ((start_mono q ht).trans cap);simpa only [field,Nat.add_zero] using e
  have actual:line m (base_.eval v) (q-1) a.cursor:=by
    intro k hk;let leaf:=issue_digit ok done_ j rep (show k<q by omega)
    apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,loc]
    simpa only [field,Nat.add_zero] using leaf.1
  have read_:Exact (cursorCell Q J) v m C a.cursor:=reading base_ (Q.minus (.constant 1)) v m C a.cursor (by change a.cursor≤q-1;omega) bound actual
  have eq_: (digits ss).reverse[j.val]'(by simp [digits])=a.cursor-1:=by
    simp only [digits,←List.map_reverse,List.getElem_map];rfl
  rw [eq_];exact read_.minus (entered ..)
end Paper7.NativeDfsBudget.Bank
#print axioms Paper7.NativeDfsBudget.Bank.current_digit
