import Paper7.NativePrimeHornerProgram
import Paper7.NativeOneHotBinary
import Paper7.NativeBinaryReverse

namespace Paper7.NativePrimeHorner
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  NativePrimeLogarithm

def littleAt (b q:Term k):Term k:=(accumulator b q).plus q
def fileAt (b q w:Term k):Term k:=(littleAt b q).plus w
def workAt (b q w:Term k):Term k:=(fileAt b q w).plus w
@[irreducible] def bytes (b q coeff n len w:Term k):Family k:=
  .seq (family b q coeff n len)
    (.seq (NativeOneHotBinary.code (w.minus (.constant 1)) q (accumulator b q)
      (littleAt b q) (workAt b q w))
      (NativeBinaryReverse.code w (littleAt b q) (fileAt b q w)))

theorem bytes_computed (b q coeff n len w:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (c:ℕ→ℕ)
    (prime:(q.eval v).Prime) (positive:0<w.eval v)
    (fit:coeff.eval v+len.eval v*n.eval v≤b.eval v)
    (small:∀j<len.eval v,c j<2^(n.eval v))
    (cb:∀j<len.eval v,view m (coeff.eval v+j*n.eval v) (n.eval v)=
      (BitStream.low (n.eval v) (c j) []).reverse):
    let out:=rows 0 m ((bytes b q coeff n len w).rows v)
    view out ((fileAt b q w).eval v) (w.eval v)=
      (BitStream.low (w.eval v) (polynomial (generator (q.eval v)) c (len.eval v)%q.eval v) []).reverse ∧
      ∀j:ℕ,j<b.eval v→ out j=m j:=by
  let m1:=rows 0 m ((family b q coeff n len).rows v)
  let m2:=rows 0 m1 ((NativeOneHotBinary.code (w.minus (.constant 1)) q (accumulator b q)
    (littleAt b q) (workAt b q w)).rows v)
  have first_:=complete b q coeff n len v m c prime fit small cb
  have wp:(w.minus (.constant 1)).eval v+1=w.eval v:=by change w.eval v-1+1=w.eval v;omega
  have a:(littleAt b q).eval v=(accumulator b q).eval v+q.eval v:=rfl
  have f:(fileAt b q w).eval v=(littleAt b q).eval v+w.eval v:=rfl
  have work_:(workAt b q w).eval v=(fileAt b q w).eval v+w.eval v:=rfl
  have high:b.eval v≤(littleAt b q).eval v:=by
    simp only [littleAt,accumulator,NativePrimePowerTable.logTop,NativePrimePowerTable.logBase,
      NativePrimePowerTable.top,Term.plus,Term.eval,Bin.eval,Term.times_value]
    omega
  have written:=NativeOneHotBinary.written (w.minus (.constant 1)) q (accumulator b q)
    (littleAt b q) (workAt b q w) v m1
    (polynomial (generator (q.eval v)) c (len.eval v)%q.eval v) (Nat.mod_lt _ prime.pos)
    a.symm.le (by rw [wp];omega) first_.1
  rw [wp] at written
  have rev:=NativeBinaryReverse.reversed w (littleAt b q) (fileAt b q w) v m2 f.symm.le
  dsimp only
  rw [bytes,Family.rows,rows_append,Family.rows,rows_append]
  refine ⟨rev.1.trans (congrArg List.reverse written.1),?_⟩
  intro j hj
  exact (rev.2 j (by omega)).trans ((written.2 j (hj.trans_le high)).trans (first_.2 j hj))

end Paper7.NativePrimeHorner
#print axioms Paper7.NativePrimeHorner.bytes_computed
