import Paper7.NativeMonicHornerLoop
import Paper7.NativeJetZero
import Paper7.NativeFixedBlocks

namespace Paper7.NativeMonicHorner
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision

def program (w n coeff acc data len:Term k):Family k:=
  .seq (zeroTemplate (w.times (n.plus (.constant 1))) acc)
    (loop w n coeff acc data len (acc.plus (w.times (n.plus (.constant 1)))))

theorem zero_slice (w r acc:ℕ) (m:ℤ→Bool) (j:ℕ) (hj:j<r):
    view (rows 0 m (zeroRows (w*r) acc)) (acc+w*j) w=encode w 0:=by
  rw [show (0:Word w)=(0:ℕ) by simp,encode_cast]
  apply (low_at ..).mpr
  intro i
  have fit:w*j+i.val<w*r:=by
    have h:=Nat.mul_le_mul_left w hj
    rw [Nat.mul_succ] at h
    omega
  have bit:=(low_at ..).mp (zero_value (w*r) acc m) ⟨w*j+i.val,fit⟩
  simpa only [Nat.add_assoc,Nat.zero_testBit] using bit

theorem program_computed (w n coeff acc data len:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (c:Fin (n.eval v+1)→ℤ) (z:ℕ→ℤ)
    (cf:coeff.eval v+w.eval v*(n.eval v+1)≤acc.eval v)
    (zf:data.eval v+w.eval v*len.eval v≤acc.eval v)
    (cb:∀j:Fin (n.eval v+1),view m (coeff.eval v+w.eval v*j.val) (w.eval v)=encode (w.eval v) (c j:Word (w.eval v)))
    (zb:∀j<len.eval v,view m (data.eval v+w.eval v*j) (w.eval v)=encode (w.eval v) (z j:Word (w.eval v))):
    let out:=rows 0 m ((program w n coeff acc data len).rows v)
    (∀j:ℕ,j<acc.eval v → out j=m j) ∧
      ∀j:Fin (n.eval v+1),view out (acc.eval v+w.eval v*j.val) (w.eval v)=
        encode (w.eval v) (reduce c ((List.range (len.eval v)).map z) j:Word (w.eval v)):=by
  let now:=rows 0 m (zeroRows (w.eval v*(n.eval v+1)) (acc.eval v))
  have old:∀j:ℕ,j<acc.eval v → now j=m j:=fun j hj=>map_old _ _ _ _ _ _ j hj
  have cnow:∀j:Fin (n.eval v+1),view now (coeff.eval v+w.eval v*j.val) (w.eval v)=encode (w.eval v) (c j:Word (w.eval v)):=by
    intro j
    apply (below_view m now (acc.eval v) _ _ old ?_).trans (cb j)
    have h:=Nat.mul_le_mul_left (w.eval v) j.isLt
    rw [Nat.mul_succ] at h
    omega
  have znow:∀j<len.eval v,view now (data.eval v+w.eval v*j) (w.eval v)=encode (w.eval v) (z j:Word (w.eval v)):=by
    intro j hj
    apply (below_view m now (acc.eval v) _ _ old ?_).trans (zb j hj)
    have h:=Nat.mul_le_mul_left (w.eval v) hj
    rw [Nat.mul_succ] at h
    omega
  have run_:=loop_steps w n coeff acc data len (acc.plus (w.times (n.plus (.constant 1)))) v now c z
    cf (by simp only [Term.plus,Term.eval,Bin.eval,Term.times_value];exact le_rfl) zf cnow znow
    (fun j=>zero_slice (w.eval v) (n.eval v+1) (acc.eval v) m j.val j.isLt) (len.eval v) le_rfl
  rw [completed] at run_
  simp only [program,Family.rows,zero_template,Term.times_value,Term.plus,Term.eval,Bin.eval,rows_append]
  change (∀j:ℕ,j<acc.eval v → rows 0 now ((loop w n coeff acc data len _).rows v) j=m j) ∧ _
  exact ⟨fun j hj=>(run_.1 j hj).trans (old j hj),run_.2⟩

end Paper7.NativeMonicHorner
#print axioms Paper7.NativeMonicHorner.program_computed
