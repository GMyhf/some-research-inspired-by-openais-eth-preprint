import Paper7.AlgebraDvrDigits

/-! Multiplication by a power of the actual DVR uniformizer exposes exactly
the stated lower-precision quotient, including the wholly hidden case. -/

namespace Paper7.SmallBall

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

abbrev truncate {p k : ℕ} (h : k≤p) : DVRWord O p →+* DVRWord O k :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right h)

omit [IsDiscreteValuationRing O] in
private theorem cancel_ideal_power {π : O} (hπ : Irreducible π) (p s : ℕ) (v : O) :
    π^p ∣ π^s*v ↔ π^(p-s) ∣ v := by
  rcases le_total s p with hs | hp
  · have he : p=s+(p-s) := (Nat.add_sub_of_le hs).symm
    conv_lhs => lhs; rw [he,pow_add]
    exact mul_dvd_mul_iff_left (pow_ne_zero s hπ.ne_zero)
  · rw [Nat.sub_eq_zero_of_le hp,pow_zero]
    exact iff_of_true ((pow_dvd_pow π hp).trans (dvd_mul_right _ _)) (one_dvd _)

theorem scaled_visibility {π : O} (hπ : Irreducible π) (p s : ℕ) (x y : DVRWord O p) :
    Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^p) (π^s)*x=
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^p) (π^s)*y ↔
    truncate (O:=O) (Nat.sub_le p s) x=truncate (O:=O) (Nat.sub_le p s) y := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  let f := Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^p)
  let g := Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^(p-s))
  change f (π^s)*f a=f (π^s)*f b ↔ g a=g b
  calc
    _ ↔ f (π^s*(a-b))=0 := by rw [map_mul,map_sub,mul_sub,sub_eq_zero]
    _ ↔ π^(p-s) ∣ a-b := (word_zero_iff hπ _ _).trans (cancel_ideal_power hπ _ _ _)
    _ ↔ g (a-b)=0 := (word_zero_iff hπ _ _).symm
    _ ↔ _ := by rw [map_sub,sub_eq_zero]

theorem word_power_unit {π : O} (hπ : Irreducible π) (p : ℕ) (x : DVRWord O p) :
    ∃ (s : ℕ) (u : (DVRWord O p)ˣ), s≤p ∧
      x=Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^p) (π^s)*u := by
  let f := Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^p)
  have hz : f (π^p)=0 := (word_zero_iff hπ p _).mpr dvd_rfl
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  change ∃ (s : ℕ) (u : (DVRWord O p)ˣ), s≤p ∧ f a=f (π^s)*u
  by_cases h : a=0
  · exact ⟨p,1,le_rfl,by simp [h,hz]⟩
  obtain ⟨s,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h hπ
  by_cases hs : s≤p
  · exact ⟨s,Units.map f.toMonoidHom u,hs,by rw [hu,map_mul,mul_comm]; rfl⟩
  · have hd : π^p ∣ a := by rw [hu]; exact (pow_dvd_pow π (by omega : p≤s)).trans (dvd_mul_left _ _)
    exact ⟨p,1,le_rfl,by simp [hz,show f a=0 from (word_zero_iff hπ p _).mpr hd]⟩

theorem doubly_scaled_visibility {π : O} (hπ : Irreducible π) {p a b : ℕ}
    (u v : (DVRWord O p)ˣ) (x y : DVRWord O p) :
    (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^p) (π^a)*u)*x*
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^p) (π^b)*v)=
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^p) (π^a)*u)*y*
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^p) (π^b)*v) ↔
    truncate (O:=O) (Nat.sub_le p (a+b)) x=truncate (O:=O) (Nat.sub_le p (a+b)) y := by
  rw [← scaled_visibility hπ]
  let f := Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^p)
  change (f (π^a)*u)*x*(f (π^b)*v)=(f (π^a)*u)*y*(f (π^b)*v) ↔ f (π^(a+b))*x=f (π^(a+b))*y
  rw [pow_add,map_mul]
  have he (z : DVRWord O p) : (f (π^a)*u)*z*(f (π^b)*v) =
      ((f (π^a)*f (π^b))*z)*((↑u: DVRWord O p)*v) := by ring
  rw [he,he]
  exact (u.isUnit.mul v.isUnit).mul_left_injective.eq_iff

#print axioms scaled_visibility
#print axioms word_power_unit
#print axioms doubly_scaled_visibility

end Paper7.SmallBall
