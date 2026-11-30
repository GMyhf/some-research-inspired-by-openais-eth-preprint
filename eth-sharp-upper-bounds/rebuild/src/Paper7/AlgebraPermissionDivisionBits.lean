import Paper7.NativeBinaryCopy
import Paper7.NativeBinaryBitwise
import Paper7.NativeBinaryCompareTemplate
import Paper7.NativeBinarySubtractTemplate
import Mathlib.Data.Nat.Bits

/-! Actual shift-and-insert rows and truth-valued comparisons needed
by integer long division. The source word and incoming bit may occur
anywhere in the already written bank. -/
namespace Paper7.PermissionDivisionBits
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
def pushRows (w a x d:ℕ):List Row:=
  copyRows w a (d+1)++[gate x x d (fun b _=>b)]

def pushT (w a x d:Term k):Family k:=.seq (copyTemplate w a (d.plus (.constant 1)))
  (gateTemplate x x d (fun b _=>b))

theorem push_template (w a x d:Term k) (v:Fin k→ℕ):
    (pushT w a x d).rows v=pushRows (w.eval v) (a.eval v) (x.eval v) (d.eval v):=by
  simp [pushT,pushRows,Family.rows,copy_template,gateTemplate,Term.plus,Term.eval,Bin.eval,gate]

theorem push_old (w a x d:ℕ) (m:ℤ→Bool) (j:ℕ) (hj:j<d):
    rows 0 m (pushRows w a x d) j=m j:=by
  rw [pushRows,rows_append];simp (disch:=omega) [rows,gate_value,copy_other,if_neg]

theorem push_value (w a x d z:ℕ) (m:ℤ→Bool) (ha:a+w≤d) (hx:x<d)
    (av:view m a w=BitStream.low w z []):
    view (rows 0 m (pushRows w a x d)) d w=BitStream.low w (Nat.bit (m x) z) []:=by
  let t:=rows 0 m (copyRows w a (d+1))
  have cv:view t (d+1) w=BitStream.low w z []:=(copy_value w a (d+1) m (.inl (by omega))).trans av
  have tx:t x=m x:=copy_other _ _ _ _ _ (.inl (by omega))
  rw [pushRows,rows_append];apply (low_at ..).mpr;intro i
  change writeRow 0 t (gate x x d (fun b _=>b)) (d+i:ℕ)=_
  by_cases hz:i.val=0
  · rw [hz,Nat.add_zero,Nat.testBit_bit_zero];simp [gate_value,tx]
  · obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero hz
    have bound:j<w:=by omega
    have digit:=(low_at ..).mp cv (⟨j,bound⟩:Fin w)
    rw [hj,Nat.testBit_bit_succ]
    simpa (disch:=omega) only [gate_value,if_neg,show d+(j+1)=d+1+j by omega] using digit

theorem less_old (w a b s:ℕ) (m:ℤ→Bool) (ha:a+w≤s) (hb:b+w≤s) (j:ℕ) (hj:j<s):
    rows 0 m (lessRows w a b s) j=m j:=by
  rw [lessRows,rows,compare_old w a b s _ ha hb j hj]
  simp (disch:=omega) [setCarry,gate_value,if_neg]

#print axioms push_value
#print axioms less_old
end Paper7.PermissionDivisionBits
