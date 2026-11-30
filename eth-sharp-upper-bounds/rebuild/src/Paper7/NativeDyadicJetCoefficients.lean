import Paper7.NativeDyadicJetPair
import Paper7.NativeDyadicScan

/-! Original Cauchy normalization is now an actual uniform program:
the two public endpoints determine the signed odd gap and slope, with
no supplied gcd, valuation, quotient, sign or coefficient bits. -/
namespace Paper7.NativeDyadic
open NativeBinary NativeCauchy WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  FinitePrecision PermissionJetRingRegisters Polynomial
open scoped Polynomial

def distanceT (t q:Term k):Term k:=(t.minus q).plus (q.minus t)
def coefficientBody (w ell e L t q d cap:Term k):Family (k+3):=
  pair w.up.up.up ell.up.up.up e.up.up.up L.up.up.up (oddTerm k) (sTerm k)
    t.up.up.up q.up.up.up d.up.up.up cap.up.up.up
def coefficients (w ell e L t q d cap:Term k):Family k:=
  .branch t q (pair w ell e L (.constant 0) (.constant 1) t q d cap)
    (scan L (distanceT t q) (coefficientBody w ell e L t q d cap))

theorem magnitude_bound {m:ℕ} (T Q:Word m):(oddGap T Q).natAbs≤2^m:=by
  have split:=congrArg Int.natAbs (gap_split T Q)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at split
  have low:=Nat.le_mul_of_pos_left (oddGap T Q).natAbs (content_pos T Q)
  have dist:=distance_eq T.val Q.val
  change distance T.val Q.val=(gap T Q).natAbs at dist
  have bound:distance T.val Q.val<2^m:=by unfold distance;have:=T.val_lt;have:=Q.val_lt;omega
  omega

theorem computed (w ell e L t q d cap:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ}
    (degree:f.natDegree=r+1) (ed:e.eval v=r+1)
    {p:ℕ} (T Q:Word p) (power:L.eval v=2^p) (tv:t.eval v=T.val) (qv:q.eval v=Q.val)
    (mem:ℤ→Bool)
    (dest:d.eval v+2*NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤cap.eval v+1):
    let S:=NativeJetStore.size (w.eval v) (ell.eval v) (r+1)
    let out:=rows 0 mem ((coefficients w ell e L t q d cap).rows v)
    (∀j:ℕ,j≤cap.eval v → (j<d.eval v ∨ d.eval v+2*S≤j) → out j=mem j) ∧
    rep f hm degree out (d.eval v) (oddGap T Q:AlgebraWord f (w.eval v) (ell.eval v)) ∧
    rep f hm degree out (d.eval v+S) (slope T Q:AlgebraWord f (w.eval v) (ell.eval v)):=by
  by_cases same:T=Q
  · have equality:t.eval v=q.eval v:=by rw [tv,qv,same]
    have program:(coefficients w ell e L t q d cap).rows v=
        (pair w ell e L (.constant 0) (.constant 1) t q d cap).rows v:=by
      rw [coefficients,Family.rows,if_pos equality]
    have first:=pair_value w ell e L (.constant 0) (.constant 1) t q d cap v f hm degree ed mem
      (by simp only [Term.eval];omega)
      (by simp only [Term.eval];rw [power];exact Nat.one_le_two_pow) dest
    have zero:oddGap T Q=0:=by rw [same];simp [oddGap,gap]
    have one:NativeCauchy.slope T Q=1:=by rw [same];simp [NativeCauchy.slope]
    dsimp only;rw [program,zero,one]
    simpa only [Term.eval,NativePublicJet.sign,Int.natCast_zero,neg_zero,ite_self,Int.cast_zero,Nat.cast_one] using first
  · have different:t.eval v≠q.eval v:=by
      intro equality
      apply same
      exact ZMod.val_injective (2^p) (tv.symm.trans (equality.trans qv))
    obtain ⟨hg,hu,hs,gap_,period,odd_⟩:=original_certificate T Q same
    have dist:(distanceT t q).eval v=distance T.val Q.val:=by
      simp only [distanceT,Term.plus,Term.minus,Term.eval,Bin.eval,tv,qv,distance]
    have program:(coefficients w ell e L t q d cap).rows v=
        (coefficientBody w ell e L t q d cap).rows
          (extend (extend (extend v (content T Q)) (halfOdd T Q)) (slope T Q)):=by
      rw [coefficients,Family.rows,if_neg different]
      apply selected L (distanceT t q) _ v power
      · simpa only [power] using hg
      · simpa only [power] using hu
      · simpa only [power] using hs
      · exact gap_.trans dist.symm
      · exact period.trans power.symm
    let V:=extend (extend (extend v (content T Q)) (halfOdd T Q)) (slope T Q)
    have eV:e.up.up.up.eval V=r+1:=by simp only [V,Term.lifted,ed]
    have bound:(oddTerm k).eval V≤L.up.up.up.eval V:=by
      simp only [oddTerm,uTerm,V,Term.plus,Term.times_value,Term.eval,Bin.eval,Term.lifted,
        extend,Fin.lastCases_last]
      rw [←odd_,power]
      exact magnitude_bound T Q
    have slope_:(sTerm k).eval V≤L.up.up.up.eval V:=by
      simpa only [sTerm,V,Term.lifted,Term.eval,extend,Fin.lastCases_last,power] using hs
    have result_:=pair_value w.up.up.up ell.up.up.up e.up.up.up L.up.up.up (oddTerm k) (sTerm k)
      t.up.up.up q.up.up.up d.up.up.up cap.up.up.up V f hm degree eV mem bound slope_
      (by simpa only [V,Term.lifted] using dest)
    have wV:w.up.up.up.eval V=w.eval v:=by simp only [V,Term.lifted]
    have ellV:ell.up.up.up.eval V=ell.eval v:=by simp only [V,Term.lifted]
    rw [wV,ellV] at result_
    have sign_:NativePublicJet.sign T.val Q.val (2*halfOdd T Q+1)=oddGap T Q:=by
      rw [←odd_];exact NativePublicJet.original_sign T Q
    dsimp only;rw [program]
    simpa only [coefficientBody,V,oddTerm,uTerm,sTerm,Term.plus,Term.times_value,Term.eval,Bin.eval,
      Term.lifted,extend,Fin.lastCases_last,tv,qv,sign_] using result_

#print axioms computed
end Paper7.NativeDyadic
