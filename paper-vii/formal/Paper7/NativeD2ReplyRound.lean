import Paper7.NativePrimeHornerBytes
import Paper7.NativeBinaryCopy
import Paper7.NativePrimeFlag
import Paper7.NativeGuardWindow

/-! One real prime candidate: evaluate the full reply and put its
whole residue word in the sequential CRT input table. -/
namespace Paper7.NativeD2Reply
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  NativePrimeLogarithm

def work (flag:Term k):Term k:=flag.plus (.constant 1)
def active (q coeff n len w dst flag:Term k):Family k:=
  .seq (NativePrimeHorner.bytes (work flag) q coeff n len w)
    (copyTemplate w (NativePrimeHorner.fileAt (work flag) q w) dst)
def guarded (q coeff n len w dst flag:Term k):Family k:=
  .seq (NativePrimeFlag.code q flag) (NativeFamilyGuard.template (active q coeff n len w dst flag) flag)

theorem active_value (q coeff n len w dst flag:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (c:ℕ→ℕ)
    (prime:(q.eval v).Prime) (wp:0<w.eval v)
    (fit:coeff.eval v+len.eval v*n.eval v≤dst.eval v)
    (space:dst.eval v+w.eval v≤flag.eval v)
    (small:∀j<len.eval v,c j<2^(n.eval v))
    (cb:∀j<len.eval v,view m (coeff.eval v+j*n.eval v) (n.eval v)=
      (BitStream.low (n.eval v) (c j) []).reverse):
    let out:=rows 0 m ((active q coeff n len w dst flag).rows v)
    view out (dst.eval v) (w.eval v)=
      (BitStream.low (w.eval v) (NativePrimeHorner.polynomial (generator (q.eval v)) c (len.eval v)%q.eval v) []).reverse ∧
      ∀j:ℕ,j<dst.eval v→ out j=m j:=by
  let mid:=rows 0 m ((NativePrimeHorner.bytes (work flag) q coeff n len w).rows v)
  have b:(work flag).eval v=flag.eval v+1:=rfl
  have first_:=NativePrimeHorner.bytes_computed (work flag) q coeff n len w v m c prime wp (by omega) small cb
  have high:(work flag).eval v≤(NativePrimeHorner.fileAt (work flag) q w).eval v:=by
    simp only [NativePrimeHorner.fileAt,NativePrimeHorner.littleAt,NativePrimeHorner.accumulator,
      NativePrimePowerTable.logTop,NativePrimePowerTable.logBase,NativePrimePowerTable.top,
      Term.plus,Term.eval,Bin.eval,Term.times_value]
    omega
  have cp:=copy_value (w.eval v) ((NativePrimeHorner.fileAt (work flag) q w).eval v) (dst.eval v) mid
    (Or.inr (by omega))
  dsimp only
  simp only [active,Family.rows,rows_append,copy_template]
  exact ⟨cp.trans first_.1,fun j hj=>(copy_other _ _ _ j mid (Or.inl hj)).trans (first_.2 j (by omega))⟩

theorem selected (q coeff n len w dst flag:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (c:ℕ→ℕ)
    (prime:(q.eval v).Prime) (odd_:q.eval v≠2) (wp:0<w.eval v)
    (fit:coeff.eval v+len.eval v*n.eval v≤dst.eval v)
    (space:dst.eval v+w.eval v≤flag.eval v)
    (small:∀j<len.eval v,c j<2^(n.eval v))
    (cb:∀j<len.eval v,view m (coeff.eval v+j*n.eval v) (n.eval v)=
      (BitStream.low (n.eval v) (c j) []).reverse):
    let out:=rows 0 m ((guarded q coeff n len w dst flag).rows v)
    view out (dst.eval v) (w.eval v)=
      (BitStream.low (w.eval v) (NativePrimeHorner.polynomial (generator (q.eval v)) c (len.eval v)%q.eval v) []).reverse ∧
      ∀j:ℕ,j<dst.eval v→ out j=m j:=by
  let mid:=rows 0 m ((NativePrimeFlag.code q flag).rows v)
  let F:=active q coeff n len w dst flag
  have tag:=NativePrimeFlag.written q flag v m
  have bit:mid (flag.eval v)=true:=tag.1.trans (decide_eq_true ⟨prime,odd_⟩)
  have words:∀j<len.eval v,view mid (coeff.eval v+j*n.eval v) (n.eval v)=
      (BitStream.low (n.eval v) (c j) []).reverse:=by
    intro j hj
    have h:=Nat.mul_le_mul_right (n.eval v) hj
    rw [Nat.succ_mul] at h
    exact (below_view m mid (flag.eval v) _ _ tag.2 (by omega)).trans (cb j hj)
  have done_:=active_value q coeff n len w dst flag v mid c prime wp fit space small words
  have seen:=NativeGuardWindow.view_ F flag v mid (dst.eval v) (w.eval v) space
  rw [bit,if_pos rfl] at seen
  dsimp only
  simp only [guarded,Family.rows,rows_append]
  refine ⟨seen.trans done_.1,?_⟩
  intro j hj
  have h:=NativeGuardWindow.cell F flag v mid j (by omega)
  rw [bit,if_pos rfl] at h
  exact h.trans ((done_.2 j hj).trans (tag.2 j (by omega)))

theorem skipped (q coeff n len w dst flag:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (skip_:¬((q.eval v).Prime ∧ q.eval v≠2)):
    let out:=rows 0 m ((guarded q coeff n len w dst flag).rows v)
    ∀j:ℕ,j<flag.eval v→ out j=m j:=by
  let mid:=rows 0 m ((NativePrimeFlag.code q flag).rows v)
  let F:=active q coeff n len w dst flag
  have tag:=NativePrimeFlag.written q flag v m
  have bit:mid (flag.eval v)=false:=tag.1.trans (decide_eq_false skip_)
  dsimp only
  simp only [guarded,Family.rows,rows_append]
  intro j hj
  have h:=NativeGuardWindow.cell F flag v mid j hj.le
  rw [bit,if_neg (by decide:¬(false=true))] at h
  exact h.trans (tag.2 j hj)

end Paper7.NativeD2Reply
#print axioms Paper7.NativeD2Reply.selected
#print axioms Paper7.NativeD2Reply.skipped
