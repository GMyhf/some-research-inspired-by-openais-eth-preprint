import Paper7.NativeDfsMaskedCoordinates

/-! The packet number already encodes its two label words. Recover
both six-bit digits at the selected coordinate from the measured
packet count, dyadic slot width, and dyadic level divisor. -/
namespace Paper7.NativeDfsBudget.Masked
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativeGraphTable NativeGraphLabels
open ModeLabels SelectedRows PermissionBareWordDigit
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBarePhysicalField PermissionBareRecordRelation

def symbolDigit (direction:Bool) (p B length_ period:Term k):PermissionBarePhysicalField.Field k:=
  let shape:=input (sixth length_);let copies:=(input B).quot (shape.mul shape);let c:=(input p).quot copies
  let label:=if direction then c.quot shape else c.rem shape
  (label.quot (input (sixth period))).rem (input (.constant 64))

theorem sixth_pow (n:ℕ):(2^n:ℕ)^6=64^n:=by rw [←pow_mul,Nat.mul_comm, pow_mul];rfl

theorem real_digit (dir:Bool) (p B L R:Term k) (v:Fin k→ℕ) (ram:ℤ→Bool) (cap:ℕ)
    (tag:Fin E→Class a) (coord:Fin a) (i:Fin (packets tag)) (pk:B.eval v=packets tag) (pid:p.eval v=i.val)
    (wd:L.eval v=2^a) (rd:R.eval v=2^coord.val):
    Exact (symbolDigit dir p B L R) v ram cap (labels tag i dir coord).val:=by
  let shape:=input (sixth L);let copies_:=(input B).quot (shape.mul shape);let c:=(input p).quot copies_
  let word:=if dir then c.quot shape else c.rem shape
  have sh:(sixth L).eval v=W a:=by rw [sixth_value,wd,sixth_pow]
  have pr:(sixth R).eval v=64^coord.val:=by rw [sixth_value,rd,sixth_pow]
  have shv:Exact shape v ram cap (W a):=sh ▸ entered _ _ _ _
  have bp:Exact (input B) v ram cap (packets tag):=pk ▸ entered _ _ _ _
  have ip:Exact (input p) v ram cap i.val:=pid ▸ entered _ _ _ _
  have wp:0<W a:=Nat.pow_pos (by decide)
  have powp:0<W a*W a:=Nat.mul_pos wp wp
  have ca:packets tag/(W a*W a)=copies tag:=Nat.mul_div_cancel_left (copies tag) powp
  have cp:Exact copies_ v ram cap (copies tag):=ca ▸ bp.div (shv.times shv) powp
  have pos:0<copies tag:=by by_contra! h;have j:=i.isLt;change i.val<classes a*copies tag at j;rw [Nat.eq_zero_of_le_zero h,Nat.mul_zero] at j;omega
  have pair:=word_parts tag i
  have actual:Exact word v ram cap (finFunctionFinEquiv (labels tag i dir)).val:=by
    cases dir
    · rw [show (finFunctionFinEquiv (labels tag i false)).val=i.val/copies tag%W a from pair.2];exact (ip.div cp pos).mod shv wp
    · rw [show (finFunctionFinEquiv (labels tag i true)).val=i.val/copies tag/W a from pair.1];exact (ip.div cp pos).div shv wp
  rw [←read_word (labels tag i dir) coord]
  exact (actual.div (show Exact (input (sixth R)) v ram cap (64^coord.val) from pr ▸ entered ..) (Nat.pow_pos (by decide))).mod (show Exact (input (.constant 64)) v ram cap 64 from entered ..) (by decide)

def enabled (p B L R:Term k):Rel k:=.not (same (symbolDigit false p B L R) (symbolDigit true p B L R))
theorem actual (p B L R:Term k) (v:Fin k→ℕ) (ram:ℤ→Bool) (cap:ℕ)
    (tag:Fin E→Class a) (d:Fin a) (i:Fin (packets tag)) (pk:B.eval v=packets tag) (pid:p.eval v=i.val)
    (wd:L.eval v=2^a) (rd:R.eval v=2^d.val):
    (enabled p B L R).holds v ram cap↔(labels tag i false d)≠(labels tag i true d):=
  not_congr ((same_ _ _ _ _ _ _ _ (real_digit false p B L R v ram cap tag d i pk pid wd rd)
    (real_digit true p B L R v ram cap tag d i pk pid wd rd)).trans Fin.val_inj)
end Paper7.NativeDfsBudget.Masked
#print axioms Paper7.NativeDfsBudget.Masked.actual
