import BooleanSummation
import Paper7.FinitePrecisionSelectedPacket

/-! On an unsupported original equality bit every nonshifted entry
carries a factor two at every legal probe. A polynomial in these
doubled Boolean inputs has total cube sum divisible by 2^K. -/
noncomputable section
namespace Paper7.FourCloneMoment.Cube
open MvPolynomial
open scoped BigOperators
variable {I R:Type} [Fintype I] [DecidableEq I] [CommRing R]
def eval_ (x:I→Bool) (P:MvPolynomial I R):R:=
  eval (fun i=>2*BooleanSummation.bitValue (x i)) P

theorem integral (P:MvPolynomial I R):(2:R)^(Fintype.card I)∣∑x:I→Bool,eval_ x P:=by
  induction P using MvPolynomial.induction_on' with
  | monomial e c=>
    let n:=∑i,e i
    let present:=Finset.univ.filter (fun i=>e i≠0)
    have count:present.card≤n:=BooleanSummation.support_le_total_degree e
    have term_ (x:I→Bool):eval_ x (monomial e c)=c*2^n*BooleanSummation.monomial present x:=by
      rw [eval_,eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
      simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,BooleanSummation.powers_on_cube]
      rw [mul_assoc]
    simp_rw [term_]
    rw [←Finset.mul_sum,BooleanSummation.sum_monomial,mul_assoc,←pow_add]
    have total:Fintype.card I≤n+(Fintype.card I-present.card):=by omega
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 total) _
  | add p q p_ q_=>
    simp only [eval_,map_add,Finset.sum_add_distrib] at *
    exact dvd_add p_ q_

def Represented (f:(I→Bool)→R):Prop:=∃P:MvPolynomial I R,∀x,f x=eval_ x P
theorem represented (f:(I→Bool)→R) (rep:Represented f):(2:R)^(Fintype.card I)∣∑x,f x:=by
  obtain ⟨P,eq_⟩:=rep;simp_rw [eq_];exact integral P
omit [Fintype I] [DecidableEq I]
theorem constant (r:R):Represented (fun _:I→Bool=>r):=⟨C r,fun _=>(eval_C ..).symm⟩
theorem coordinate (i:I):Represented (fun x:I→Bool=>(2:R)*BooleanSummation.bitValue (x i)):=⟨X i,fun x=>by simp [eval_]⟩
theorem plus {f g:(I→Bool)→R} (a:Represented f) (b:Represented g):Represented (fun x=>f x+g x):=by
  obtain ⟨P,p⟩:=a;obtain ⟨Q,q⟩:=b;exact ⟨P+Q,fun x=>by simp only [p,q,eval_,map_add]⟩
theorem times {f g:(I→Bool)→R} (a:Represented f) (b:Represented g):Represented (fun x=>f x*g x):=by
  obtain ⟨P,p⟩:=a;obtain ⟨Q,q⟩:=b;exact ⟨P*Q,fun x=>by simp only [p,q,eval_,map_mul]⟩
theorem neg {f:(I→Bool)→R} (a:Represented f):Represented (fun x=>-f x):=by
  obtain ⟨P,p⟩:=a;exact ⟨-P,fun x=>by simp only [p,eval_,map_neg]⟩
theorem sum {J:Type} [Fintype J] (f:J→(I→Bool)→R) (rep:∀j,Represented (f j)):Represented (fun x=>∑j,f j x):=by
  choose P good using rep
  exact ⟨∑j,P j,fun x=>by simp only [good,eval_,map_sum]⟩
theorem product {J:Type} [Fintype J] (f:J→(I→Bool)→R) (rep:∀j,Represented (f j)):Represented (fun x=>∏j,f j x):=by
  choose P good using rep
  exact ⟨∏j,P j,fun x=>by simp only [good,eval_,map_prod]⟩
theorem power {f:(I→Bool)→R} (a:Represented f) (k:ℕ):Represented (fun x=>f x^k):=by
  obtain ⟨P,p⟩:=a;exact ⟨P^k,fun x=>by simp only [p,eval_,map_pow]⟩

theorem nonshifted {m:ℕ} (o t d:FinitePrecision.Word m) (z:R) (miss:t≠d):
    (2:R)∣NativeCauchy.probe R o t d z:=by
  obtain ⟨q,eq_⟩:=NativeCauchy.slope_even miss
  unfold NativeCauchy.probe
  rw [eq_,Nat.cast_mul,Nat.cast_ofNat]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _

end Paper7.FourCloneMoment.Cube
#print axioms Paper7.FourCloneMoment.Cube.integral
#print axioms Paper7.FourCloneMoment.Cube.nonshifted
