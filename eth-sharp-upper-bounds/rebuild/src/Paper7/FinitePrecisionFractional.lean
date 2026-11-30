import Paper7.FinitePrecisionRefinement
import Paper7.AlgebraFractionalErrors

/-! Low jets of genuine fraction-field polynomial shadows, permitting
unbounded coefficient poles. The initial pivot is selected from the
actual support of the dilated polynomial. -/

namespace Paper7.RadixGrid

open scoped BigOperators
open MvPolynomial
open Paper7.SmallBall (DivAt divAt_mono normalize_fractional_error normalized_precision)

variable {A K I : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Algebra A K] [IsFractionRing A K] [Fintype I]

omit [IsDiscreteValuationRing A] in
private theorem cancel_field_power {π : A} (hπ : π≠0) (s h : ℕ) (c : K) :
    DivAt π (s+h) (algebraMap A K (π^s)*c) ↔ DivAt π h c := by
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨u,?_⟩
    have hpow : algebraMap A K (π^s) ≠ 0 := fun hz => (pow_ne_zero _ hπ)
      ((IsFractionRing.injective A K) (hz.trans (map_zero _).symm))
    apply mul_left_cancel₀ hpow
    rw [hu]
    simp only [pow_add,map_mul,mul_assoc]
  · rintro ⟨u,rfl⟩
    exact ⟨u,by simp only [pow_add,map_mul,mul_assoc]⟩

/-- c is the actual weighted content up to a unit, and Q is an integral
primitive part. This is a property of the formally dilated polynomial. -/
def FractionPrimitive (π : A) (b : ℕ) (F : MvPolynomial I K) (c : K) (Q : MvPolynomial I A) : Prop :=
  c≠0 ∧ MvPolynomial.map (IsLocalRing.residue A) Q≠0 ∧
    scalePoly (algebraMap A K (π^b)) F = C c * MvPolynomial.map (algebraMap A K) Q

/-- A low coefficient failing precision h produces an actual bad pivot of
the dilated polynomial and an integral primitive polynomial. -/
theorem fractional_primitive {π : A} (hπ : π≠0) (b d h : ℕ) (F : MvPolynomial I K)
    (bad : ∃α, order α≤d ∧ ¬DivAt π h (coeff α F)) :
    ∃c Q, FractionPrimitive π b F c Q ∧ ¬DivAt π (b*d+h) c := by
  classical
  let G := scalePoly (algebraMap A K (π^b)) F
  obtain ⟨α,hα,hbad⟩ := bad
  have hw : ¬DivAt π (b*d+h) (coeff α G) := by
    intro he
    apply hbad
    apply (cancel_field_power hπ (b*order α) h _).mp
    have hcoef : coeff α G = algebraMap A K (π^(b*order α))*coeff α F := by
      rw [show G=scalePoly (algebraMap A K (π^b)) F from rfl,coeff_scalePoly,← map_pow,← pow_mul]
    rw [← hcoef]
    exact divAt_mono (Nat.add_le_add_right (Nat.mul_le_mul_left b hα) h) he
  have ha : α∈G.support := MvPolynomial.mem_support_iff.mpr
    (fun hz => hw ⟨0,by simp [hz]⟩)
  let coeffs (j : G.support) := coeff j.val G
  have hbad' : ∃j, ¬DivAt π (b*d+h) (coeffs j) := ⟨⟨α,ha⟩,hw⟩
  obtain ⟨j,a,hj,he,hc⟩ := normalize_fractional_error π (b*d+h) coeffs hbad'
  let Q : MvPolynomial I A := ∑ u : G.support, monomial u.val (a u)
  have hQ (β) : coeff β Q = if hz : β∈G.support then a ⟨β,hz⟩ else 0 := by
    simp only [Q,coeff_sum,coeff_monomial]
    by_cases hz : β∈G.support
    · rw [dif_pos hz,Finset.sum_eq_single_of_mem (⟨β,hz⟩ : G.support) (Finset.mem_univ _)]
      · simp
      · intro z _ hn
        exact if_neg (fun he => hn (Subtype.ext he))
    · rw [dif_neg hz]
      apply Finset.sum_eq_zero
      intro z _
      apply if_neg
      intro he
      exact hz (he ▸ z.property)
  refine ⟨coeffs j,Q,⟨fun hz => hc ⟨0,by simp [hz]⟩,?_,?_⟩,hc⟩
  · intro hz
    have e := congrArg (coeff j.val) hz
    rw [coeff_map,hQ,dif_pos j.property,hj,map_one,coeff_zero] at e
    exact one_ne_zero e
  · ext β
    rw [coeff_C_mul,coeff_map,hQ]
    by_cases hb : β∈G.support
    · rw [dif_pos hb,mul_comm]
      exact he ⟨β,hb⟩
    · rw [dif_neg hb,map_zero,mul_zero]
      exact MvPolynomial.notMem_support_iff.mp hb

/-- A formal degree cap implies the residual primitive degree cap without
any bound on coefficient pole depths. -/
theorem FractionPrimitive.degree {π : A} {b : ℕ} {F : MvPolynomial I K} {c : K} {Q : MvPolynomial I A}
    (H : FractionPrimitive π b F c Q) :
    (MvPolynomial.map (IsLocalRing.residue A) Q).totalDegree ≤ F.totalDegree := by
  classical
  apply Finset.sup_le
  intro β hβ
  rw [order_sum]
  apply order_le_degree
  apply MvPolynomial.mem_support_iff.mpr
  intro hz
  have he := congrArg (coeff β) H.2.2
  rw [coeff_scalePoly,hz,mul_zero,coeff_C_mul,coeff_map] at he
  have hQ : coeff β Q = 0 := (IsFractionRing.injective A K)
    (by rw [map_zero]; exact (mul_eq_zero.mp he.symm).resolve_left H.1)
  exact (MvPolynomial.mem_support_iff.mp hβ) (by rw [coeff_map,hQ,map_zero])

/-- A uniform lower valuation -L of the original coefficients gives the
other source degree bound after dilation. -/
theorem FractionPrimitive.degree_of_poles {π : A} (hπ : π≠0) {b d h L : ℕ} (hb : 0<b) (hh : 0<h)
    {F : MvPolynomial I K} {c : K} {Q : MvPolynomial I A}
    (H : FractionPrimitive π b F c Q) (hc : ¬DivAt π (b*d+h) c)
    (poles : ∀β, DivAt π 0 (algebraMap A K (π^L)*coeff β F)) :
    (MvPolynomial.map (IsLocalRing.residue A) Q).totalDegree ≤ d+(h-1+L)/b := by
  classical
  apply Finset.sup_le
  intro β hβ
  rw [order_sum]
  by_contra! hgt
  have hb' : b*d+h+L ≤ b*order β := by
    have hh' := Nat.lt_mul_div_succ (h-1+L) hb
    have ht := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hgt)
    rw [Nat.mul_succ,Nat.mul_add] at ht
    rw [Nat.mul_succ] at hh'
    omega
  have hu : IsUnit (coeff β Q) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    (by simpa only [coeff_map] using MvPolynomial.mem_support_iff.mp hβ)
  obtain ⟨iv,hiv⟩ := hu.exists_right_inv
  obtain ⟨w,hw⟩ := poles β
  simp only [pow_zero,one_mul] at hw
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hb'
  have he := congrArg (coeff β) H.2.2
  rw [coeff_scalePoly,← map_pow,← pow_mul,coeff_C_mul,coeff_map,hs] at he
  apply hc
  apply (cancel_field_power hπ L (b*d+h) c).mp
  refine ⟨π^s*w*iv,?_⟩
  calc
    _ = algebraMap A K (π^L)*(c*algebraMap A K (coeff β Q))*algebraMap A K iv := by
      rw [mul_assoc,mul_assoc,← map_mul,hiv,map_one,mul_one]
    _ = algebraMap A K (π^(b*d+h+L+s))*(algebraMap A K (π^L)*coeff β F)*algebraMap A K iv := by
      rw [← he]; ring
    _ = _ := by rw [hw]; simp only [pow_add,map_mul]; ring

/-- The full arbitrary-prefix fractional-shadow low-jet implication. A bad
trace is assumed to meet the stated cap on its reduced primitive degree.
The content, common prefix, all test values and realizing input are derived. -/
theorem fractional_trace_jet {q n : ℕ} {T : Type*} [Fintype T] (hq : 1<q)
    (π : A) (hπ : Irreducible π) (digit : Fin q→A) (h0 : digit (digitIndex q hq 0)=0)
    (hsep : Function.Injective (fun r => IsLocalRing.residue A (digit r)))
    (b d h D k p : ℕ) (hh : 0<h)
    (hp : b*d+h+k*D+factorialLoss q (Fintype.card T*D/q^k)≤p)
    (E : T→MvPolynomial (Fin n) K)
    (bound : ∀t, (∃α,order α≤d ∧ ¬DivAt π h (coeff α (E t))) →
      ∀c Q, FractionPrimitive π b (E t) c Q → ¬DivAt π (b*d+h) c →
        (MvPolynomial.map (IsLocalRing.residue A) Q).totalDegree ≤ D)
    (selector : (Fin n→ℕ)→(Fin n→ℕ)→T)
    (realized : ∀t, ∃u v, (∀i,u i<q^k) ∧ (∑i,v i)≤Fintype.card T*D/q^k ∧ selector u v=t)
    (works : ∀u v, (∀i,u i<q^k) → (∑i,v i)≤Fintype.card T*D/q^k →
      DivAt π p (eval (fun i => algebraMap A K
        (π^b*(node q hq π digit (u i)+π^k*node q hq π digit (v i)))) (E (selector u v)))) :
    ∃t u v, (∀i,u i<q^k) ∧ (∑i,v i)≤Fintype.card T*D/q^k ∧ selector u v=t ∧
      ∀α, order α≤d → DivAt π h (coeff α (E t)) := by
  classical
  have hex : ∃t, ∀α, order α≤d → DivAt π h (coeff α (E t)) := by
    by_contra! hbad
    choose c Q H hc using (fun t => fractional_primitive hπ.ne_zero b d h (E t) (hbad t))
    have hdeg (t : T) := bound t (hbad t) (c t) (Q t) (H t) (hc t)
    let B := Fintype.card T*D
    have hsum : (∑t,(MvPolynomial.map (IsLocalRing.residue A) (Q t)).totalDegree) ≤ B := by
      simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,B] using
        Finset.sum_le_sum (fun t (_ : t∈Finset.univ) => hdeg t)
    have hz : IsLocalRing.residue A π=0 :=
      not_ne_iff.mp (fun hn => hπ.not_isUnit ((IsLocalRing.residue_ne_zero_iff_isUnit π).mp hn))
    obtain ⟨u,hu,a,P,ha,hP,hD,he⟩ := refine_prefix hq π hπ.ne_zero hz (uniformizer_divides π hπ)
      digit h0 hsep k D B Q (fun t => (H t).2.1) hdeg hsum
    obtain ⟨v,hv,hn⟩ := simultaneous_primitive_sample q hq π hπ.ne_zero hz digit h0 hsep P hP (B/q^k) hD
    let t := selector u v
    let y (i : Fin n) := node q hq π digit (v i)
    let x (i : Fin n) := node q hq π digit (u i)+π^k*y i
    have hval := congrArg (eval (fun i => algebraMap A K (x i))) (H t).2.2
    simp only [eval_scalePoly,map_mul,eval_C,eval_map] at hval
    have hmap : eval₂ (algebraMap A K) (fun i => algebraMap A K (x i)) (Q t) =
        algebraMap A K (eval x (Q t)) := (eval₂_comp (algebraMap A K) x (Q t)).symm
    rw [hmap] at hval
    have he' : eval x (Q t) = π^(a t)*eval y (P t) := he t y
    rw [he',map_mul] at hval
    have hw := works u v hu hv
    change DivAt π p (eval (fun i => algebraMap A K (π^b*x i)) (E t)) at hw
    simp only [map_mul] at hw
    rw [hval,mul_left_comm] at hw
    let e := b*d+h-1
    have heq : e+1=b*d+h := by dsimp [e]; omega
    have heprec : a t+e+(factorialLoss q (B/q^k)+1)≤p := by
      have ht := ha t
      dsimp [e,B]; omega
    apply hn t
    apply normalized_precision hπ e (a t) (factorialLoss q (B/q^k)+1) p heprec (c t)
    · rw [heq]
      exact hc t
    · simpa only [mul_assoc] using hw
  obtain ⟨t,ht⟩ := hex
  obtain ⟨u,v,hu,hv,e⟩ := realized t
  exact ⟨t,u,v,hu,hv,e,ht⟩

#print axioms fractional_trace_jet
#print axioms fractional_primitive
#print axioms FractionPrimitive.degree
#print axioms FractionPrimitive.degree_of_poles

end Paper7.RadixGrid
