import Paper7.GlobalSlotOriginal
import Paper7.AlgebraNativeBorder

/-! An actual bounded rational program with one common scalar output is
fed to the existing characteristic-zero circuit separator. The precision
is the tested unequal-scale minimum and the actual common pole budget. -/
noncomputable section
namespace Paper7.GlobalTaylor.Separation
open NumericalPrecision Dyadic NativeTopology GlobalSlot MvPolynomial SharedCircuit BalancedFactors
open scoped Classical

theorem odd_den (q:ℚ) (whole:At rational 0 q):¬2∣q.den:=by
  by_cases eq_:q=0
  · simp [eq_]
  · change ((0:ℤ):WithTop ℤ)≤rational q at whole;rw [rational_value _ eq_] at whole
    intro div;have nd:¬2∣q.num.natAbs:=by intro nv;have imp:=Nat.dvd_gcd nv div;rw [q.reduced.gcd_eq_one] at imp;omega
    have pos:=one_le_padicValNat_of_dvd q.den_ne_zero div
    have h:=WithTop.coe_le_coe.mp whole;change 0≤(padicValNat 2 q.num.natAbs:ℤ)-(padicValNat 2 q.den:ℤ) at h
    rw [padicValNat.eq_zero_of_not_dvd nd] at h;omega

theorem compatible_congruence (a b:ℚ) (k:ℕ) (h:Error rational k a b):Congruent a b k:=by
  let u:=(a-b)/(2:ℚ)^k
  have zero:=at_div rational h (pow_value rational normalized k);rw [Int.sub_self] at zero
  exact ⟨u,odd_den u zero,by dsimp [u];field_simp⟩

theorem original {J A:Type} [Fintype J] [Nonempty J] {m g gates:ℕ}
    (program:Program (Node (Bare m ℚ)) g) (out:Ref (Bare m ℚ) g) (cap:g≤gates)
    (select:A→J↪Fin m) (block:Fin m→J) (own:∀a j,block (select a j)=j)
    (T:A→ℤ) (h:J→ℕ) (p lam:ℤ) (cert:MvPolynomial A ℤ)
    (nonzero:eval T cert≠0) (vanish:∀y∈coordinateOutputs ℂ m gates (fun a=>(ones J).embDomain (select a)),aeval y cert=0)
    (integral:∀m0,At rational 0 (coeff m0 (C ((2:ℚ)^lam)*bareOutput program out)))
    (samples:∀a u,Error rational p (eval (sparse (select a) block h u) (bareOutput program out)) (targetCorner h (T a:ℚ) u))
    (quality:(padicValInt 2 (eval T cert):ℤ)<min (p-volume h) ((minScale h:ℤ)-lam)):False:=by
  let k:=padicValInt 2 (eval T cert)+1
  let y:=fun a=>SlotCoeff (select a) (bareOutput program out)
  have image:y∈coordinateOutputs ℚ m gates (fun a=>(ones J).embDomain (select a)):=⟨g,cap,program,out,fun _=>rfl⟩
  have all_ (a:A):Congruent (y a) (T a:ℚ) k:=by
    have e:=sparse_recovery rational normalized (select a) block (own a) h (minScale h) (minScale_le h) p lam (bareOutput program out) (T a:ℚ)
      (sparse_common rational normalized _ _ _ integral) (samples a)
    apply compatible_congruence;exact error_mono rational (by dsimp [k];omega) e
  have bound:=separator_ceiling _ T cert nonzero vanish k y image all_
  dsimp [k] at bound;omega

end Paper7.GlobalTaylor.Separation
#print axioms Paper7.GlobalTaylor.Separation.original
