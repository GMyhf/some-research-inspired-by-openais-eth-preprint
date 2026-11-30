import Paper7.AlgebraSmallBall
import Paper7.AlgebraTreeLattice
import Mathlib.Tactic.Ring

/-! Primitive normalization and precision loss for actual fraction-field
error coefficients, including arbitrarily negative valuations. -/

namespace Paper7.SmallBall

open scoped BigOperators

instance indicesFintype : (ms : List ℕ) → Fintype (Indices ms)
  | [] => inferInstanceAs (Fintype Unit)
  | m::ms =>
    letI := indicesFintype ms
    inferInstanceAs (Fintype (Fin m × Indices ms))

variable {A K : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Algebra A K] [IsFractionRing A K]

/-- Membership in π^h A inside the fraction field. -/
def DivAt (π : A) (h : ℕ) (x : K) : Prop := ∃ u : A, x = algebraMap A K (π^h*u)

omit [IsDomain A] [IsDiscreteValuationRing A] [IsFractionRing A K] in
theorem divAt_mono {π : A} {p k : ℕ} {x : K} (hk : k≤p) (h : DivAt π p x) :
    DivAt π k x := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hk
  exact ⟨π^v*u,by rw [pow_add,mul_assoc]⟩

/-- A bad finite error has a genuinely bad maximal-valuation-norm
coefficient. All coefficient ratios lie in A and the pivot ratio is one. -/
theorem normalize_fractional_error {ι : Type*} [Fintype ι] (π : A) (h : ℕ) (c : ι → K)
    (bad : ∃ i, ¬DivAt π h (c i)) :
    ∃ (p : ι) (a : ι → A), a p = 1 ∧ (∀ i, c i = algebraMap A K (a i)*c p) ∧
      ¬DivAt π h (c p) := by
  classical
  obtain ⟨i,hi⟩ := bad
  haveI : Nonempty ι := ⟨i⟩
  let ν := ValuationRing.valuation A K
  obtain ⟨p,_,hp⟩ := Finset.univ.exists_max_image (fun i => ν (c i)) Finset.univ_nonempty
  have hf (i : ι) : ∃ r : A, r • c p = c i := hp i (Finset.mem_univ _)
  choose a ha using hf
  have hc (i : ι) : c i = algebraMap A K (a i)*c p := by simpa only [Algebra.smul_def] using (ha i).symm
  have hbad : ¬DivAt π h (c p) := by
    rintro ⟨b,hb⟩
    apply hi
    exact ⟨a i*b,by rw [hc i,hb,← map_mul]; ring_nf⟩
  have hp0 : c p ≠ 0 := by
    intro hh
    exact hbad ⟨0,by simp [hh]⟩
  refine ⟨p,a,?_,hc,hbad⟩
  apply IsFractionRing.injective A K
  apply mul_right_cancel₀ hp0
  rw [map_one,one_mul,← hc p]

/-- The predecessor power divided by a bad pivot lies in the valuation
ring, also when the pivot has a pole of arbitrary size. -/
theorem integral_pivot_inverse {π : A} (hπ : Irreducible π) (k : ℕ) (c : K)
    (hc : ¬DivAt π (k+1) c) :
    ∃ r : A, algebraMap A K (π^k) = algebraMap A K r*c := by
  let ν := ValuationRing.valuation A K
  rcases le_total (ν (algebraMap A K (π^k))) (ν c) with h | h
  · obtain ⟨r,hr⟩ := h
    exact ⟨r,by simpa only [Algebra.smul_def] using hr.symm⟩
  · obtain ⟨a,ha⟩ := h
    rw [Algebra.smul_def] at ha
    have hu : IsUnit a := by
      by_contra hn
      have hm : a ∈ IsLocalRing.maximalIdeal A := hn
      rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ,
        Ideal.mem_span_singleton] at hm
      obtain ⟨s,hs⟩ := hm
      apply hc
      refine ⟨s,?_⟩
      rw [← ha,hs,← map_mul,pow_succ]
      ring_nf
    obtain ⟨u,hu⟩ := hu
    refine ⟨↑u⁻¹,?_⟩
    rw [← ha,← hu,← mul_assoc,← map_mul]
    simp

theorem eval_scalar {S R : Type*} [CommRing R] (f : S → R) (ms : List ℕ)
    (c : Indices ms → R) (u : R) (x : Inputs S ms) :
    eval f ms (fun i => u*c i) x = u*eval f ms c x := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rcases x with ⟨y,x⟩
    simp only [eval,ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem map_eval {S R B : Type*} [CommRing R] [CommRing B] (f : R →+* B)
    (g : S → R) (ms : List ℕ) (c : Indices ms → R) (x : Inputs S ms) :
    f (eval g ms c x) = eval (fun z => f (g z)) ms (fun i => f (c i)) x := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rcases x with ⟨y,x⟩
    simp [eval,map_sum,map_mul,ih]

theorem eval_dilate {S R : Type*} [CommRing R] (f : S → R) (ms : List ℕ)
    (c : Indices ms → R) (s : R) (x : Inputs S ms) :
    eval (fun z => s*f z) ms c x = s^ms.length*eval f ms c x := by
  induction ms with
  | nil => simp [eval]
  | cons m ms ih =>
    rcases x with ⟨y,x⟩
    simp only [eval,List.length_cons,ih,pow_succ,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem eval_sub {S R : Type*} [CommRing R] (f : S → R) (ms : List ℕ)
    (c g : Indices ms → R) (x : Inputs S ms) :
    eval f ms (fun i => c i-g i) x = eval f ms c x - eval f ms g x := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rcases x with ⟨y,x⟩
    simp [eval,ih,mul_sub,Finset.sum_sub_distrib]

omit [IsDomain A] [IsDiscreteValuationRing A] [IsFractionRing A K] in
theorem eval_normalized {S : Type*} (g : S → A) (ms : List ℕ) (a : Indices ms → A)
    (c : Indices ms → K) (p : Indices ms) {π : A} (b : ℕ)
    (hc : ∀ i, c i = algebraMap A K (a i)*c p) (x : Inputs S ms) :
    eval (fun z => algebraMap A K (π^b*g z)) ms c x =
      algebraMap A K (π^(b*ms.length))*c p*algebraMap A K (eval g ms a x) := by
  have he : c = (fun i => c p*algebraMap A K (a i)) := funext (fun i => (hc i).trans (mul_comm _ _))
  simp only [map_mul,eval_dilate]
  conv_lhs => rw [he,eval_scalar]
  rw [← map_eval,← map_pow,← pow_mul,mul_assoc]

theorem normalized_precision {π : A} (hπ : Irreducible π) (k bd T pr : ℕ)
    (hp : bd+k+T ≤ pr) (c : K) (hc : ¬DivAt π (k+1) c) (v : A)
    (he : DivAt π pr (algebraMap A K (π^bd)*c*algebraMap A K v)) :
    π^T ∣ v := by
  obtain ⟨d,hd⟩ := divAt_mono hp he
  obtain ⟨r,hr⟩ := integral_pivot_inverse hπ k c hc
  refine ⟨r*d,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero (bd+k) hπ.ne_zero)
  apply IsFractionRing.injective A K
  calc
    _ = algebraMap A K r*(algebraMap A K (π^bd)*c*algebraMap A K v) := by
      rw [pow_add,map_mul,map_mul,hr]; ring
    _ = _ := by rw [hd]; simp only [pow_add,map_mul]; ring

#print axioms normalize_fractional_error
#print axioms integral_pivot_inverse
#print axioms eval_normalized
#print axioms normalized_precision

end Paper7.SmallBall
