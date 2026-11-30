import Paper7.AlgebraMultiaffineDigits

/-! The nonhomogeneous A1 extension: independent scaled DVR digits,
fractional coefficient errors, low-degree recovery, and realized traces. -/

namespace Paper7.Multiaffine
open SmallBall
open scoped BigOperators

variable {O A K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Finite (IsLocalRing.ResidueField O)] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Algebra A K] [IsFractionRing A K]

omit [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Finite (IsLocalRing.ResidueField O)] [IsDiscreteValuationRing A] in
theorem scaled_bad {π : A} (hπ : Irreducible π) (b d d₀ h : ℕ) (hd : d≤d₀)
    (c : K) (bad : ¬DivAt π h c) :
    ¬DivAt π (b*d₀+h) (algebraMap A K (π^(b*d))*c) := by
  intro hx
  obtain ⟨a,ha⟩ := divAt_mono (Nat.add_le_add_right (Nat.mul_le_mul_left b hd) h) hx
  apply bad
  refine ⟨a,?_⟩
  apply mul_left_cancel₀ (show algebraMap A K (π^(b*d))≠0 from
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (pow_ne_zero _ hπ.ne_zero))
  rw [ha,pow_add]
  simp only [map_mul,mul_assoc]

omit [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Finite (IsLocalRing.ResidueField O)] [IsDomain A] [IsDiscreteValuationRing A]
  [IsFractionRing A K] in
theorem dilated_normalization {S : Type*} (g : S → A) {n : ℕ} (π : A) (b : ℕ)
    (c : Mask n → K) (a : Mask n → A) (pivot : K)
    (hc : ∀ q,algebraMap A K (π^(b*degree q))*c q=algebraMap A K (a q)*pivot)
    (x : Points S n) :
    value (fun z=>algebraMap A K (π^b*g z)) n c x=
      pivot*algebraMap A K (value g n a x) := by
  simp only [map_mul]
  rw [value_dilate]
  have he : (fun q=>(algebraMap A K (π^b))^(degree q)*c q)=
      (fun q=>pivot*algebraMap A K (a q)) := by
    funext q
    rw [←map_pow,←pow_mul,hc,mul_comm]
  rw [he,value_scale,←value_map]

/-- Every bad low coefficient gives a primitive dilated error. Its
maximal unit support is selected from the actual normalized coefficients. -/
theorem bad_multiaffine_trace (φ : O →+* A) {π : O} (hπ : Irreducible π)
    (hφ : Irreducible (φ π)) (T b d₀ D h pr : ℕ) (hh : 0<h)
    (hp : b*d₀+(h-1)+T≤pr) (lift : DVRWord O T → O)
    (hlift : ∀ z,Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^T) (lift z)=z)
    {n : ℕ} (c : Mask n → K) (hdeg : ∀ q,D<degree q→c q=0)
    (bad : ∃ q,degree q≤d₀ ∧ ¬DivAt (φ π) h (c q)) :
    chance (fun x=>DivAt (φ π) pr
      (value (fun z=>algebraMap A K ((φ π)^b*φ (lift z))) n c x))≤
      exactTail (Nat.card (IsLocalRing.ResidueField O):ℚ)⁻¹ D T := by
  classical
  let d (q : Mask n) := algebraMap A K ((φ π)^(b*degree q))*c q
  have badD : ∃ q,¬DivAt (φ π) (b*d₀+h) (d q) := by
    obtain ⟨q,hq,hbad⟩:=bad
    exact ⟨q,scaled_bad hφ b (degree q) d₀ h hq (c q) hbad⟩
  obtain ⟨v,a,ha,hca,hva⟩ := normalize_fractional_error (φ π) (b*d₀+h) d badD
  have hv : d v≠0 := by
    intro eqn
    exact hva ⟨0,by simp [eqn]⟩
  obtain ⟨p,hpiv⟩ := primitive_exists a ⟨v,ha ▸ isUnit_one⟩
  have hzero (q : Mask n) (hq : D<degree q) : a q=0 := by
    have hc0 : d q=0 := by simp [d,hdeg q hq]
    have hz : algebraMap A K (a q)*d v=0 := (hca q).symm.trans hc0
    apply IsFractionRing.injective A K
    simpa only [map_zero] using (mul_eq_zero.mp hz).resolve_right hv
  have hpd : degree p≤D := by
    by_contra! hn
    exact hpiv.1.ne_zero (hzero p hn)
  refine (le_trans (chance_mono ?_) (primitive_small_ball φ hπ hφ T lift hlift a p hpiv)).trans
    (tail_degree_mono φ hπ hφ T lift hlift hpd)
  intro x hx
  have ev := dilated_normalization (fun z=>φ (lift z)) (φ π) b c a (d v) hca x
  have hbad : ¬DivAt (φ π) (b*d₀+(h-1)+1) (d v) := by
    simpa only [Nat.add_assoc,Nat.sub_add_cancel (by omega : 1≤h)] using hva
  apply normalized_precision hφ (b*d₀+(h-1)) 0 T pr (by simpa using hp) (d v) hbad
  simpa only [pow_zero,map_one,one_mul,ev] using hx

/-- A single realized trace recovers every coefficient of degree at
most d₀. Different-degree terms, arbitrary earlier poles, and arbitrary
digit-dependent selection are all retained in the quantified objects. -/
theorem adaptive_multiaffine_extraction {ι : Type*} [Fintype ι]
    (φ : O →+* A) {π : O} (hπ : Irreducible π) (hφ : Irreducible (φ π))
    (T b d₀ D h pr : ℕ) (hh : 0<h) (hp : b*d₀+(h-1)+T≤pr)
    (lift : DVRWord O T → O)
    (hlift : ∀ z,Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^T) (lift z)=z)
    {n : ℕ} (P : ι → Mask n → K) (H : Mask n → A)
    (hdeg : ∀ r q,D<degree q→P r q=algebraMap A K (H q))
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
      apply bad_multiaffine_trace φ hπ hφ T b d₀ D h pr hh hp lift hlift (E r)
      · intro q hq;simp only [E,hdeg r q hq,sub_self]
      · exact hbad r
    exact budget.not_ge (selected_cover sel C cov _ hm)
  obtain ⟨r,hr⟩:=good
  refine ⟨r,realized r,?_⟩
  intro q hq
  obtain ⟨a,ha⟩:=hr q hq
  refine ⟨a,?_⟩
  rw [map_add,←ha]
  dsimp only [E];abel

#print axioms scaled_bad
#print axioms dilated_normalization
#print axioms bad_multiaffine_trace
#print axioms adaptive_multiaffine_extraction
end Paper7.Multiaffine
