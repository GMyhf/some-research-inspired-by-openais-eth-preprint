import Paper7.FinitePrecisionNativeContent
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Int.NatAbs

/-! The dyadic cancellation in the original public Cauchy factors has
a unique bounded multiplicative certificate. The actual finite scan
can find it using only addition, subtraction, multiplication and equality. -/
namespace Paper7.NativeDyadic
open NativeCauchy FinitePrecision

def distance (t q : ℕ):ℕ:=(t-q)+(q-t)

theorem distance_eq (t q : ℕ):distance t q=((t:ℤ)-q).natAbs:=by
  unfold distance
  rcases le_total t q with h|h
  · rw [Int.natAbs_natCast_sub_natCast_of_le h];omega
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h];omega

theorem certificate_gcd {m a g u s : ℕ}
    (gap_:g*(2*u+1)=a) (period:g*s=2^m):a.gcd (2^m)=g:=by
  have odd_:Odd (2*u+1):=⟨u,by omega⟩
  have ds:s∣2^m:=⟨g,by simpa only [Nat.mul_comm] using period.symm⟩
  have cop:Nat.Coprime (2*u+1) s:=(odd_.coprime_two_right.pow_right m).of_dvd_right ds
  rw [←gap_,←period,Nat.gcd_mul_left,cop.gcd_eq_one,Nat.mul_one]

theorem certificate_unique {m a g u s g' u' s' : ℕ}
    (gap_:g*(2*u+1)=a) (period:g*s=2^m)
    (gap':g'*(2*u'+1)=a) (period':g'*s'=2^m):
    g'=g ∧ u'=u ∧ s'=s:=by
  have geq:g'=g:=(certificate_gcd gap' period').symm.trans (certificate_gcd gap_ period)
  subst g'
  have positive:0<g:=by
    have hp:=Nat.two_pow_pos m
    by_contra! hz
    have gz:g=0:=by omega
    rw [gz,Nat.zero_mul] at period
    omega
  have keq:2*u'+1=2*u+1:=Nat.eq_of_mul_eq_mul_left positive (gap'.trans gap_.symm)
  exact ⟨rfl,by omega,Nat.eq_of_mul_eq_mul_left positive (period'.trans period.symm)⟩

def halfOdd {m:ℕ} (t q:Word m):ℕ:=(oddGap t q).natAbs/2

theorem original_certificate {m:ℕ} (t q:Word m) (different:t≠q):
    let g:=content t q;let u:=halfOdd t q;let s:=slope t q
    g≤2^m ∧ u≤2^m ∧ s≤2^m ∧
      g*(2*u+1)=distance t.val q.val ∧ g*s=2^m ∧
      (oddGap t q).natAbs=2*u+1:=by
  have odd_:Odd (oddGap t q).natAbs:=(oddGap_odd different).natAbs
  obtain ⟨k,hk⟩:=odd_
  have ku:halfOdd t q=k:=by unfold halfOdd;omega
  have hu:(oddGap t q).natAbs=2*halfOdd t q+1:=by omega
  have split:=congrArg Int.natAbs (gap_split t q)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at split
  have dist:distance t.val q.val=(gap t q).natAbs:=distance_eq _ _
  have small:distance t.val q.val<2^m:=by unfold distance;have:=t.val_lt;have:=q.val_lt;omega
  have gp:=content_pos t q
  have ub:halfOdd t q≤2^m:=by
    have low:=Nat.le_mul_of_pos_left (oddGap t q).natAbs gp
    omega
  have sb:slope t q≤2^m:=by
    have low:=Nat.le_mul_of_pos_left (slope t q) gp
    rw [period_split] at low;exact low
  dsimp only
  exact ⟨Nat.le_of_dvd (Nat.two_pow_pos _) (content_dvd_period t q),ub,sb,
    by rw [←hu,split,dist],period_split t q,hu⟩

#print axioms certificate_unique
#print axioms original_certificate
end Paper7.NativeDyadic
