import Paper7.NativeRationalLocalValue
import Paper7.AlgebraPrecisionBudget

/-! When different Taylor rows arrive at their own nominal precision, a
parent can perform its entire origin sum in one wider accumulator and
discard the low bits once. No child is evaluated at the accumulator
width. -/
noncomputable section
namespace Paper7.NativeDfsOrigin
open TruncatedProbeMenu NativeCauchy FinitePrecision NativeRationalLocalProgram
open scoped BigOperators

def oriented (A D:ℤ):ℤ:=if D<0 then -A else A

theorem oriented_ratio (A D:ℤ):((oriented A D:ℤ):ℚ)/(D.natAbs:ℚ)=(A:ℚ)/(D:ℚ):=by
  have abs_:(D.natAbs:ℚ)=|(D:ℚ)|:=by rw [←Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
  rw [abs_];by_cases neg:D<0
  · have nq:(D:ℚ)<0:=by exact_mod_cast neg
    simp only [oriented,if_pos neg,Int.cast_neg,abs_of_neg nq,neg_div_neg_eq]
  · have nq:0≤(D:ℚ):=by exact_mod_cast le_of_not_gt neg
    simp only [oriented,if_neg neg,abs_of_nonneg nq]

def multiplier (B p:ℕ) (A D:ℤ):Word (B+p):=
  value (B+p) B (oriented A D) D.natAbs

theorem factor (b B:ℕ) (A D:ℤ) (nz:D≠0) (height:D.natAbs≤2^B) (small:b≤B)
    (r:Base) (clear_:rationalMap r=(2:ℚ)^b*((A:ℚ)/(D:ℚ))):
    localized B (oriented A D) D.natAbs=(2:Base)^(B-b)*r:=by
  apply rationalMap_injective
  rw [localized_rational _ _ _ (Int.natAbs_pos.mpr nz) height,oriented_ratio,map_mul,map_pow,map_ofNat,clear_,
    ←mul_assoc,←pow_add,Nat.sub_add_cancel small]

theorem rounded_row (p b B:ℕ) (A D:ℤ) (nz:D≠0) (height:D.natAbs≤2^B) (small:b≤B)
    (r:Base) (clear_:rationalMap r=(2:ℚ)^b*((A:ℚ)/(D:ℚ)))
    (x:Base) (u:Word (p+b)) (received:u=reduce (p+b) x):
    multiplier B p A D*(u.val:Word (B+p))=
      reduce (B+p) (localized B (oriented A D) D.natAbs*x):=by
  let a:=localized B (oriented A D) D.natAbs
  have lift_:(2:Base)^(p+b)∣(u.val:Base)-x:=(PromisePrecision.reduce_zero_iff _ _).mp (by
    rw [map_sub,map_natCast,ZMod.natCast_zmod_val,received,sub_self])
  obtain ⟨z,hz⟩:=lift_
  have vanish:reduce (B+p) (a*((u.val:Base)-x))=0:=by
    apply (PromisePrecision.reduce_zero_iff _ _).mpr
    refine ⟨r*z,?_⟩
    have power:((2:Base)^(B-b))*(2:Base)^(p+b)=2^(B+p):=by rw [←pow_add];congr 1;omega
    rw [show a=_ from factor b B A D nz height small r clear_,hz,←power];ring
  have same:reduce (B+p) (a*(u.val:Base))=reduce (B+p) (a*x):=by
    simpa only [mul_sub,map_sub,sub_eq_zero] using vanish
  rw [multiplier,local_reduction _ _ _ _ (Int.natAbs_pos.mpr nz) height,←map_natCast (reduce (B+p)) u.val,←map_mul]
  exact same

theorem shifted {I:Type*} [Fintype I] (p B:ℕ) (A D:I→ℤ) (loss:I→ℕ)
    (nz:∀i,D i≠0) (height:∀i,(D i).natAbs≤2^B) (small:∀i,loss i≤B)
    (clear_:∀i,(2:ℚ)^(loss i)*((A i:ℚ)/(D i:ℚ))∈NativeIntegral.O)
    (x:I→Base) (u:(i:I)→Word (p+loss i)) (received:∀i,u i=reduce (p+loss i) (x i))
    (y:Base) (origin:∑i,((A i:ℚ)/(D i:ℚ))*rationalMap (x i)=rationalMap y):
    let acc:=∑i,multiplier B p (A i) (D i)*((u i).val:Word (B+p))
    2^B∣acc.val ∧ publicShift p B acc=reduce p y:=by
  classical
  have row_ (i:I):multiplier B p (A i) (D i)*((u i).val:Word (B+p))=
      reduce (B+p) (localized B (oriented (A i) (D i)) (D i).natAbs*x i):=by
    obtain ⟨r,hr⟩:=clear_ i
    exact rounded_row _ _ _ _ _ (nz i) (height i) (small i) r hr _ _ (received i)
  have pulled:(∑i,localized B (oriented (A i) (D i)) (D i).natAbs*x i)=(2:Base)^B*y:=by
    apply rationalMap_injective
    simp only [map_sum,map_mul,map_pow,map_ofNat,localized_rational _ _ _ (Int.natAbs_pos.mpr (nz _)) (height _),
      oriented_ratio,←origin,Finset.mul_sum,mul_assoc]
  simp only [row_,←map_sum,pulled];exact PromisePrecision.scaled_word p B y
end Paper7.NativeDfsOrigin
#print axioms Paper7.NativeDfsOrigin.shifted
