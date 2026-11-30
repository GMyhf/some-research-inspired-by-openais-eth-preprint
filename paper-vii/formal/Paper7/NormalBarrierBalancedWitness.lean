import Paper7.NormalBarrierPeriods

/-! Exact half density and Walsh support for the NB2c predicate on its
original b,x,y coordinates. The paired y coordinates number 2m. The
coefficient calculation holds for every Boolean x-background, in
particular the indicator of any chosen witness list. -/

noncomputable section
namespace Paper7.NormalBarrier.BalancedWitness

open QuadraticVerifier TraceSlices
open scoped BigOperators Classical

abbrev PairSpace (m : ℕ) := X m × X m
abbrev Domain (w m : ℕ) := X w × (PairSpace m × F)
abbrev Frequencies (w m : ℕ) := F × (Form w × PairSpace m)

def value (C : X w → F) (z : Domain w m) : F :=
  z.2.2 + (C z.1 + dot z.2.1.1 z.2.1.2)

def background (W : Finset (X w)) (x : X w) : F := if x ∈ W then 1 else 0

/-- Fixing x and the 2m paired bits leaves exactly one accepting b. -/
def acceptedEquiv (C : X w → F) : {z : Domain w m // value C z = 1} ≃ X w × PairSpace m where
  toFun z := (z.val.1,z.val.2.1)
  invFun z := ⟨(z.1, z.2, 1 - (C z.1 + dot z.2.1 z.2.2)), by simp [value]⟩
  left_inv := by
    rintro ⟨⟨x, ⟨y,b⟩⟩, h⟩
    apply Subtype.ext
    have hb : 1 - (C x + dot y.1 y.2) = b := by
      change b + (C x + dot y.1 y.2) = 1 at h
      rw [← h,add_sub_cancel_right]
    simp [hb]
  right_inv _ := rfl

theorem exact_half (C : X w → F) (m : ℕ) :
    Fintype.card {z : Domain w m // value C z = 1} = 2^(w+2*m) := by
  rw [Fintype.card_congr (acceptedEquiv C)]
  simp only [Fintype.card_prod,card_cube]
  rw [show w+2*m = w+(m+m) by omega, pow_add, pow_add]

def signCoeff (C : X w → F) (f : Form w) : ℤ := ∑ x : X w, phase (C x)*phase (f x)

theorem nonzero_sign (C : X w → F) : ∃ f : Form w, signCoeff C f ≠ 0 := by
  have inversion (y : X w) :
      (∑ f : Form w, signCoeff C f * phase (f y)) = (2:ℤ)^w * phase (C y) := by
    simp only [signCoeff, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, kernel_orthogonal, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring
  by_contra! zeros
  have eq := inversion 0
  simp only [zeros,zero_mul,Finset.sum_const_zero] at eq
  have nz : phase (C 0) ≠ 0 := by unfold phase; split <;> decide
  exact (mul_ne_zero (by positivity) nz) eq.symm

private theorem orthogonal_dot (u v : X m) :
    (∑ y : X m, phase (dot u y)*phase (dot v y)) = if u=v then (2:ℤ)^m else 0 := by
  have bits : (∀ i, u i + v i = 0) ↔ u=v := by
    simp only [CharTwo.add_eq_zero,funext_iff]
  simpa only [QuadraticVerifier.dot_add,phase_product,bits] using
    (QuadraticVerifier.orthogonal m (fun i => u i + v i))

theorem paired_walsh (p q : X m) :
    (∑ u : X m, ∑ v : X m, phase (dot u v) * phase (dot p u + dot q v)) =
      (2:ℤ)^m * phase (dot p q) := by
  have inner (u : X m) : (∑ v : X m, phase (dot u v) * phase (dot p u + dot q v)) =
      phase (dot p u) * (if u=q then (2:ℤ)^m else 0) := by
    rw [← orthogonal_dot u q, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [phase_product]
    ring
  simp_rw [inner]
  simp [mul_ite, mul_comm]

def coeff (C : X w → F) (k : Frequencies w m) : ℤ :=
  ∑ z : Domain w m, (if value C z = 1 then 1 else 0) *
    phase (k.1*z.2.2 + (k.2.1 z.1 + (dot k.2.2.1 z.2.1.1 + dot k.2.2.2 z.2.1.2)))

def support (C : X w → F) (m : ℕ) :=
  Finset.univ.filter (fun k : Frequencies w m => coeff C k ≠ 0)

theorem coeff_formula (C : X w → F) (f : Form w) (p q : X m) :
    coeff C (1,f,p,q) = -(signCoeff C f) * ((2:ℤ)^m * phase (dot p q)) := by
  have bit (h t : F) :
      (∑ b : F, (if b+h=1 then (1:ℤ) else 0)*phase (b+t)) = -phase h*phase t := by
    decide +revert
  have point (x : X w) (u v : X m) :
      -phase (C x + dot u v) * phase (f x + (dot p u + dot q v)) =
      -(phase (C x) * phase (f x)) * (phase (dot u v) * phase (dot p u + dot q v)) := by
    rw [phase_product (C x),phase_product (f x)]
    ring
  unfold coeff value
  simp only [Fintype.sum_prod_type,one_mul,bit,point,←Finset.mul_sum,paired_walsh]
  simp only [signCoeff,←Finset.sum_neg_distrib,Finset.sum_mul]

theorem spectrum_lower (C : X w → F) (m : ℕ) : 2^(2*m) ≤ (support C m).card := by
  obtain ⟨f, hf⟩ := nonzero_sign C
  let entry (p : PairSpace m) : support C m :=
    ⟨(1,f,p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [coeff_formula]
      have nz : phase (dot p.1 p.2) ≠ 0 := by unfold phase; split <;> decide
      exact mul_ne_zero (neg_ne_zero.mpr hf) (mul_ne_zero (by positivity) nz)⟩⟩
  have embeds : Function.Injective entry := by
    intro a b eq
    exact congrArg (fun z : support C m => z.val.2.2) eq
  have count := Fintype.card_le_of_injective entry embeds
  simpa only [Fintype.card_prod,card_cube,Fintype.card_coe, two_mul, pow_add] using count

end Paper7.NormalBarrier.BalancedWitness

#print axioms Paper7.NormalBarrier.BalancedWitness.exact_half
#print axioms Paper7.NormalBarrier.BalancedWitness.paired_walsh
#print axioms Paper7.NormalBarrier.BalancedWitness.spectrum_lower
