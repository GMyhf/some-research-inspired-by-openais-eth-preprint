import Paper7.NormalBarrierBinaryModulusTrial

/-! Packed binary-word addition and multiplication. A multiplier of width
k triggers exactly k modular shifts and no more than k row additions. -/

namespace Paper7.NormalBarrier.BinaryModulus
open QuadraticVerifier Polynomial QuotientRecovery.BinaryBasis
open scoped BigOperators Polynomial

theorem poly_add (a b : Row k) : polyWord (addRow a b)=polyWord a+polyWord b := by
  ext i
  by_cases inside : i<k
  · simp only [polyWord,fromFn_coeff_low _ inside,entry_add,coeff_add]
  · simp only [polyWord,fromFn_coeff_high _ (Nat.le_of_not_gt inside),coeff_add,add_zero]

def multiplyBits (modulus a : Row (d+1)) : (k : ℕ) → (Fin k → F) → Row (d+1) × ℕ × ℕ
  | 0,_ => (zeroWord _,0,0)
  | k+1,v =>
    let more := multiplyBits modulus a k (v ∘ Fin.succ)
    let shifted := push modulus more.1 0
    if v 0=0 then (shifted,more.2.1+1,more.2.2) else (addRow shifted a,more.2.1+1,more.2.2+1)

theorem multiplyBits_exact (modulus a : Row (d+1)) (k : ℕ) (v : Fin k → F) :
    decode modulus (multiplyBits modulus a k v).1=
      AdjoinRoot.mk (divisor modulus) (fromFn k v)*decode modulus a ∧
    (multiplyBits modulus a k v).2.1=k ∧ (multiplyBits modulus a k v).2.2≤k := by
  induction k with
  | zero => simp [multiplyBits,decode,zero_word,fromFn]
  | succ k ih =>
    obtain ⟨correct,steps,adds⟩ := ih (v ∘ Fin.succ)
    let child := multiplyBits modulus a k (v ∘ Fin.succ)
    have step : decode modulus (push modulus child.1 0)=
        AdjoinRoot.mk (divisor modulus) Polynomial.X*(AdjoinRoot.mk (divisor modulus) (fromFn k (v ∘ Fin.succ))*decode modulus a) := by
      rw [decode_push,C_0,add_zero,map_mul,←decode,correct]
    have sum : decode modulus (addRow (push modulus child.1 0) a)=decode modulus (push modulus child.1 0)+decode modulus a := by
      simp only [decode,poly_add,map_add]
    rcases field_zero_or_one (v 0) with z | one
    · simp only [multiplyBits,z,if_true,steps,fromFn_cons,C_0,add_zero,map_mul]
      exact ⟨step.trans (mul_assoc _ _ _).symm,trivial,adds.trans (Nat.le_succ _)⟩
    · simp only [multiplyBits,steps,fromFn_cons,one,map_add,map_mul,map_one]
      refine ⟨sum.trans ?_,rfl,Nat.add_le_add_right adds 1⟩
      rw [step]; ring

def multiply (modulus a b : Row (d+1)) := multiplyBits modulus a (d+1) (entry b)

theorem multiply_exact (modulus a b : Row (d+1)) :
    decode modulus (multiply modulus a b).1=decode modulus a*decode modulus b ∧
    (multiply modulus a b).2.1=d+1 ∧ (multiply modulus a b).2.2≤d+1 := by
  obtain ⟨good,shifts,adds⟩ := multiplyBits_exact modulus a (d+1) (entry b)
  exact ⟨good.trans (mul_comm _ _),shifts,adds⟩

noncomputable def wordLinear (k : ℕ) : (Fin k → F) →ₗ[F] P where
  toFun v := fromFn k v
  map_add' a b := by
    ext i
    by_cases h : i<k
    · simp only [coeff_add,fromFn_coeff_low _ h,Pi.add_apply]
    · simp only [coeff_add,fromFn_coeff_high _ (Nat.le_of_not_gt h),add_zero]
  map_smul' s v := by
    ext i
    by_cases h : i<k
    · simp only [coeff_smul,fromFn_coeff_low _ h,Pi.smul_apply,RingHom.id_apply]
    · simp only [coeff_smul,fromFn_coeff_high _ (Nat.le_of_not_gt h),smul_zero]

noncomputable def chartMap (modulus : Row (d+1)) := (AdjoinRoot.mkₐ (divisor modulus)).toLinearMap.comp (wordLinear (d+1))

theorem chart_packed (modulus : Row (d+1)) (v : Fin (d+1) → F) : chartMap modulus v=decode modulus (packed v) := by
  change AdjoinRoot.mk _ (fromFn _ v)=AdjoinRoot.mk _ (fromFn _ (entry (packed v)))
  rw [show entry (packed v)=v from funext (entry_packed v)]

theorem chart_bijective (modulus : Row (d+1)) : Function.Bijective (chartMap modulus) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v h
    rw [chart_packed,decode_zero] at h
    have yes := (isZero_word _).mpr h
    simp only [isZero,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq,entry_packed] at yes
    exact funext yes
  · intro y
    induction y using AdjoinRoot.induction_on with
    | ih p =>
      let g := divisor modulus
      let r := p %ₘ g
      have low : r.degree<d+1 := by
        have cap := degree_modByMonic_lt p (divisor_monic modulus)
        rw [degree_eq_natDegree (divisor_monic _).ne_zero,divisor_degree] at cap
        exact cap
      let v (i : Fin (d+1)) := r.coeff i.val
      have code : fromFn (d+1) v=r := by
        ext i
        by_cases h : i<d+1
        · exact fromFn_coeff_low _ h
        · rw [fromFn_coeff_high _ (Nat.le_of_not_gt h),(degree_lt_iff_coeff_zero _ _).mp low _ (Nat.le_of_not_gt h)]
      refine ⟨v,?_⟩
      change (AdjoinRoot.mk g) (fromFn (d+1) v)=(AdjoinRoot.mk g) p
      rw [code,show r=p-g*(p /ₘ g) from modByMonic_eq_sub_mul_div p (divisor_monic _),map_sub,map_mul,
        AdjoinRoot.mk_self,zero_mul,sub_zero]

noncomputable def chart (modulus : Row (d+1)) : (Fin (d+1) → F) ≃ₗ[F] AdjoinRoot (divisor modulus) :=
  LinearEquiv.ofBijective _ (chart_bijective modulus)

theorem chart_word (modulus r : Row (d+1)) : chart modulus (entry r)=decode modulus r := rfl

end Paper7.NormalBarrier.BinaryModulus

#print axioms Paper7.NormalBarrier.BinaryModulus.multiply_exact
#print axioms Paper7.NormalBarrier.BinaryModulus.chart_bijective
