import Paper7.NativePrimeHornerLoop
import Paper7.NativePrimeLogTable

namespace Paper7.NativePrimeHorner
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  NativePrimeLogarithm

def accumulator (b q:Term k):Term k:=NativePrimePowerTable.logTop b q
def family (b q coeff n len:Term k):Family k:=
  .seq (NativePrimePowerTable.program b q)
    (.seq (NativePrimeBinaryResidue.family (accumulator b q) q (.constant 0) (.constant 0))
      (loop q (NativePrimePowerTable.top b q) (accumulator b q) coeff n len))

theorem complete (b q coeff n len:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (c:ℕ→ℕ)
    (prime:(q.eval v).Prime) (fit:coeff.eval v+len.eval v*n.eval v≤b.eval v)
    (small:∀j<len.eval v,c j<2^(n.eval v))
    (cb:∀j<len.eval v,view m (coeff.eval v+j*n.eval v) (n.eval v)=
      (BitStream.low (n.eval v) (c j) []).reverse):
    let out:=rows 0 m ((family b q coeff n len).rows v)
    (∀j<q.eval v,out ((accumulator b q).eval v+j:ℕ)=
      decide (j=polynomial (generator (q.eval v)) c (len.eval v)%q.eval v)) ∧
      ∀j:ℕ,j<b.eval v→ out j=m j:=by
  let a:=accumulator b q
  let g:=NativePrimePowerTable.top b q
  let first_:=rows 0 m ((NativePrimePowerTable.program b q).rows v)
  let init_:=rows 0 first_ ((NativePrimeBinaryResidue.family a q (.constant 0) (.constant 0)).rows v)
  have high:b.eval v≤a.eval v:=by
    simp only [a,accumulator,NativePrimePowerTable.logTop,NativePrimePowerTable.logBase,
      NativePrimePowerTable.top,Term.plus,Term.eval,Bin.eval,Term.times_value]
    omega
  have gf:g.eval v+q.eval v≤a.eval v:=by
    change (NativePrimePowerTable.top b q).eval v+q.eval v≤
      (NativePrimePowerTable.logBase b q).eval v+(q.times (q.minus (.constant 1))).eval v
    change _≤(NativePrimePowerTable.top b q).eval v+q.eval v+_
    omega
  have table:=NativePrimePowerTable.complete b q v m prime
  have zero:=NativePrimeBinaryResidue.word a q (.constant 0) (.constant 0) v first_ 0
    prime.pos (by change 0+0≤_;omega) (by change 0<1;decide) (by rfl)
  have zs:(NativePrimeBinaryResidue.result a q (.constant 0)).eval v=a.eval v:=by
    simp only [NativePrimeBinaryResidue.result,Term.plus,Term.eval,Bin.eval,Term.times_value,Nat.zero_mul,Nat.add_zero]
  have gb:∀j<q.eval v,init_ (g.eval v+j:ℕ)=decide (j=generator (q.eval v)):=by
    intro j hj
    exact (zero.2 _ (by omega)).trans (table.1 j hj)
  have old:∀j:ℕ,j<b.eval v→ init_ j=m j:=by
    intro j hj
    exact (zero.2 j (hj.trans_le high)).trans (table.2.2 j hj)
  have words:∀j<len.eval v,view init_ (coeff.eval v+j*n.eval v) (n.eval v)=
      (BitStream.low (n.eval v) (c j) []).reverse:=by
    intro j hj
    have bound:coeff.eval v+j*n.eval v+n.eval v≤b.eval v:=by
      have h:=Nat.mul_le_mul_right (n.eval v) hj
      rw [Nat.succ_mul] at h
      omega
    exact (below_view m init_ (b.eval v) _ _ old bound).trans (cb j hj)
  have initial:∀j<q.eval v,init_ (a.eval v+j:ℕ)=decide (j=0):=by
    intro j hj
    simpa only [zs,Nat.zero_mod] using zero.1 j hj
  have all_:=steps q g a coeff n len v init_ (generator (q.eval v)) c prime.pos
    (generator_ok _ prime).2.1 gf (fit.trans high) small gb words initial (len.eval v) le_rfl
  dsimp only
  simp only [family,Family.rows,rows_append]
  constructor
  · intro j hj
    have h:=all_.1 j hj
    rw [evaluated] at h
    exact h
  · intro j hj
    exact (all_.2 j (hj.trans_le high)).trans (old j hj)

end Paper7.NativePrimeHorner
#print axioms Paper7.NativePrimeHorner.complete
