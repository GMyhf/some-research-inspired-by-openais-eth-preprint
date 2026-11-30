import Paper7.AlgebraMultiaffineAdaptive

/-! Primitive-reduction degree suffices even with arbitrarily many
nonzero higher-degree coefficients before reduction. -/

namespace Paper7.Multiaffine
open SmallBall
open scoped BigOperators

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K]

/-- An actual integral primitive normalization of the coefficient
array. High coefficients need only lie in the maximal ideal. -/
def PrimitiveDegree {n : ℕ} (c : Mask n → K) (D : ℕ) : Prop :=
  ∃ (p : Mask n) (a : Mask n → A),a p=1 ∧
    (∀ q,c q=algebraMap A K (a q)*c p) ∧ ∀ q,D<degree q→¬IsUnit (a q)

def dilated {n : ℕ} (π : A) (b : ℕ) (c : Mask n → K) (q : Mask n) : K :=
  algebraMap A K (π^(b*degree q))*c q

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Finite (IsLocalRing.ResidueField O)] [IsDomain A] [IsDiscreteValuationRing A]
  [IsFractionRing A K]

theorem bad_primitive_trace (φ : O →+* A) {π : O} (hπ : Irreducible π)
    (hφ : Irreducible (φ π)) (T b d₀ D h pr : ℕ) (hh : 0<h)
    (hp : b*d₀+(h-1)+T≤pr) (lift : DVRWord O T → O)
    (hlift : ∀ z,Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^T) (lift z)=z)
    {n : ℕ} (c : Mask n → K) (hdeg : PrimitiveDegree (A:=A) (dilated (φ π) b c) D)
    (bad : ∃ q,degree q≤d₀ ∧ ¬DivAt (φ π) h (c q)) :
    chance (fun x=>DivAt (φ π) pr
      (value (fun z=>algebraMap A K ((φ π)^b*φ (lift z))) n c x))≤
      exactTail (Nat.card (IsLocalRing.ResidueField O):ℚ)⁻¹ D T := by
  classical
  obtain ⟨v,a,ha,hca,hhigh⟩:=hdeg
  let r:=dilated (φ π) b c v
  have hb : ¬DivAt (φ π) (b*d₀+h) r := by
    obtain ⟨q,hq,badq⟩:=bad
    rintro ⟨u,hu⟩
    apply scaled_bad hφ b (degree q) d₀ h hq (c q) badq
    refine ⟨a q*u,?_⟩
    change dilated (φ π) b c q=_
    dsimp only [r] at hu
    rw [hca q,hu,←map_mul]
    congr 1;ring
  obtain ⟨p,hpiv⟩ := primitive_exists a ⟨v,ha ▸ isUnit_one⟩
  have hpd : degree p≤D := by
    by_contra! hgt
    exact hhigh p hgt hpiv.1
  refine (le_trans (chance_mono ?_) (primitive_small_ball φ hπ hφ T lift hlift a p hpiv)).trans
    (tail_degree_mono φ hπ hφ T lift hlift hpd)
  intro x hx
  have ev := dilated_normalization (fun z=>φ (lift z)) (φ π) b c a r hca x
  have hbad : ¬DivAt (φ π) (b*d₀+(h-1)+1) r := by
    simpa only [Nat.add_assoc,Nat.sub_add_cancel (by omega : 1≤h)] using hb
  apply normalized_precision hφ (b*d₀+(h-1)) 0 T pr (by simpa using hp) r hbad
  simpa only [pow_zero,map_one,one_mul,ev] using hx

/-- Original A1 primitive-reduction variant, with the same precision,
trace count and low-coefficient conclusion as the ordinary degree case. -/
theorem adaptive_primitive_extraction {ι : Type*} [Fintype ι]
    (φ : O →+* A) {π : O} (hπ : Irreducible π) (hφ : Irreducible (φ π))
    (T b d₀ D h pr : ℕ) (hh : 0<h) (hp : b*d₀+(h-1)+T≤pr)
    (lift : DVRWord O T → O)
    (hlift : ∀ z,Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^T) (lift z)=z)
    {n : ℕ} (P : ι → Mask n → K) (H : Mask n → A)
    (hdeg : ∀ r,(∃ q,degree q≤d₀ ∧ ¬DivAt (φ π) h (P r q-algebraMap A K (H q)))→
      PrimitiveDegree (A:=A)
      (dilated (φ π) b (fun q=>P r q-algebraMap A K (H q))) D)
    (sel : Points (DVRWord O T) n → ι) (realized : Function.Surjective sel)
    (out : Points (DVRWord O T) n → K)
    (shadow : ∀ x,DivAt (φ π) pr
      (value (fun z=>algebraMap A K ((φ π)^b*φ (lift z))) n (P (sel x)) x-out x))
    (correct : ∀ x,DivAt (φ π) pr
      (out x-algebraMap A K (value (fun z=>(φ π)^b*φ (lift z)) n H x)))
    (budget : (Fintype.card ι:ℚ)*exactTail (Nat.card (IsLocalRing.ResidueField O):ℚ)⁻¹ D T<1) :
    ∃ r : ι,(∃ x,sel x=r) ∧ ∀ q,degree q≤d₀→∃ a : A,
      P r q=algebraMap A K (H q+(φ π)^h*a) := by
  classical
  let g (z : DVRWord O T) := (φ π)^b*φ (lift z)
  let E (r : ι) (q : Mask n) := P r q-algebraMap A K (H q)
  let C (r : ι) (x : Points (DVRWord O T) n) :=
    DivAt (φ π) pr (value (fun z=>algebraMap A K (g z)) n (E r) x)
  have cov (x) : C (sel x) x := by
    obtain ⟨a,ha⟩:=shadow x
    obtain ⟨c,hc⟩:=correct x
    refine ⟨a+c,?_⟩
    change value (fun z=>algebraMap A K (g z)) n (fun q=>P (sel x) q-algebraMap A K (H q)) x=_
    rw [value_sub,←value_map (algebraMap A K) g n H,mul_add,map_add,←ha,←hc]
    dsimp only [g];abel
  have good : ∃ r,∀ q,degree q≤d₀→DivAt (φ π) h (E r q) := by
    by_contra! hbad
    have hm : ∀ r,chance (C r)≤exactTail (Nat.card (IsLocalRing.ResidueField O):ℚ)⁻¹ D T := by
      intro r
      exact bad_primitive_trace φ hπ hφ T b d₀ D h pr hh hp lift hlift (E r)
        (hdeg r (hbad r)) (hbad r)
    exact budget.not_ge (selected_cover sel C cov _ hm)
  obtain ⟨r,hr⟩:=good
  refine ⟨r,realized r,?_⟩
  intro q hq
  obtain ⟨a,ha⟩:=hr q hq
  refine ⟨a,?_⟩
  rw [map_add,←ha]
  dsimp only [E];abel

#print axioms bad_primitive_trace
#print axioms adaptive_primitive_extraction
end Paper7.Multiaffine
