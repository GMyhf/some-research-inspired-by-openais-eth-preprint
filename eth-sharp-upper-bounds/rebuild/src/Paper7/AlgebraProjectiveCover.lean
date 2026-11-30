import Paper7.AlgebraDvrDigits
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! The sharp two-coordinate finite grid. The two charts give a smaller
injectivity proof of the cover lower bound, using one normalized point per
projective class. The ordinary full grid and extension ring are explicit. -/

namespace Paper7.SmallBall

abbrev Chart (S : Type*) [CommRing S] := S ⊕ {c : S // ¬IsUnit c}

def chartPoint {S : Type*} [CommRing S] : Chart S → S × S
  | .inl a => (a,1)
  | .inr c => (1,c.1)

def chartLine {S : Type*} [CommRing S] : Chart S → S × S
  | .inl a => (1,-a)
  | .inr c => (-c.1,1)

def planeValue {S R : Type*} [CommRing S] [CommRing R] (f : S →+* R) (u v : R) (p : S×S) :=
  f p.1*u+f p.2*v

private theorem left_unit {R : Type*} [CommRing R] {x u v : R}
    (hu : IsUnit u ∨ IsUnit v) (h : x*u+v=0) : IsUnit u := by
  rcases hu with hl | hr
  · exact hl
  · apply isUnit_of_mul_isUnit_right (x:=x)
    rw [eq_neg_of_add_eq_zero_left h]
    exact hr.neg

private theorem right_unit {R : Type*} [CommRing R] {x u v : R}
    (hu : IsUnit u ∨ IsUnit v) (h : u+x*v=0) : IsUnit v := by
  rcases hu with hl | hr
  · apply isUnit_of_mul_isUnit_right (x:=x)
    rw [eq_neg_of_add_eq_zero_right h]
    exact hl.neg
  · exact hr

theorem at_most_one_chart {S R : Type*} [CommRing S] [CommRing R] (f : S →+* R)
    (hin : Function.Injective f) (huF : ∀ z, IsUnit (f z) → IsUnit z)
    (u v : R) (hu : IsUnit u ∨ IsUnit v) {s t : Chart S}
    (hs : planeValue f u v (chartPoint s) = 0) (ht : planeValue f u v (chartPoint t) = 0) :
    s=t := by
  have cross (a : S) (b : {c : S // ¬ IsUnit c}) (ha : f a*u+v=0) (hb : u+f b.1*v=0) : False := by
    apply b.2 (huF _ (isUnit_of_mul_isUnit_left (y:=v) ?_))
    rw [eq_neg_of_add_eq_zero_right hb]
    exact (left_unit hu ha).neg
  cases s <;> cases t <;> simp only [planeValue,chartPoint,map_one,one_mul] at hs ht
  case inl.inl a b =>
    exact congrArg Sum.inl (hin ((left_unit hu hs).mul_left_injective
      (add_right_cancel (hs.trans ht.symm))))
  case inl.inr a b => exact False.elim (cross a b hs ht)
  case inr.inl a b => exact False.elim (cross b a ht hs)
  case inr.inr a b =>
    exact congrArg Sum.inr (Subtype.ext (hin ((right_unit hu hs).mul_left_injective
      (add_left_cancel (hs.trans ht.symm)))))

theorem chart_cover_lower {S R ι : Type*} [CommRing S] [CommRing R] [Finite ι]
    (f : S →+* R) (hin : Function.Injective f) (huF : ∀ z, IsUnit (f z) → IsUnit z)
    (u v : ι → R) (hprim : ∀ i, IsUnit (u i) ∨ IsUnit (v i))
    (cover : ∀ xy : S×S, ∃ i, planeValue f (u i) (v i) xy = 0) :
    Nat.card (Chart S) ≤ Nat.card ι := by
  choose sel hs using fun d => cover (chartPoint d)
  apply Nat.card_le_card_of_injective sel
  intro a b hab
  exact at_most_one_chart f hin huF _ _ (hprim (sel b)) (hab ▸ hs a) (hs b)

theorem chart_cover_upper {S : Type*} [CommRing S] (total : ∀ x y : S, x ∣ y ∨ y ∣ x) :
    (∀ c : Chart S, IsUnit (chartLine c).1 ∨ IsUnit (chartLine c).2) ∧
      ∀ x y : S, ∃ c : Chart S, planeValue (RingHom.id S) (chartLine c).1 (chartLine c).2 (x,y)=0 := by
  constructor
  · rintro (a|b) <;> simp [chartLine]
  · intro x y
    by_cases h : y ∣ x
    · obtain ⟨s,hs⟩ := h
      refine ⟨.inl s,?_⟩
      simp [planeValue,chartLine,hs]
    · obtain ⟨s,hs⟩ := (total x y).resolve_right h
      have hn : ¬IsUnit s := by
        intro hu
        obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp hu
        exact h ⟨r,by rw [hs,mul_assoc,hr,mul_one]⟩
      refine ⟨.inr ⟨s,hn⟩,?_⟩
      simp [planeValue,chartLine,hs]

variable {O A : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]

theorem dvr_word_unit_iff (T : ℕ) (ht : 0<T) (x : O) :
    IsUnit (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^T) x) ↔ IsUnit x := by
  constructor
  · intro hx
    let q : DVRWord O T →+* IsLocalRing.ResidueField O := Ideal.Quotient.factor (Ideal.pow_le_self ht.ne')
    apply (IsLocalRing.residue_ne_zero_iff_isUnit x).mp
    exact (hx.map q).ne_zero
  · exact fun hx => hx.map _

theorem dvr_word_comparable (T : ℕ) (x y : DVRWord O T) : x ∣ y ∨ y ∣ x := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
  rcases le_total (IsDiscreteValuationRing.addVal O x) (IsDiscreteValuationRing.addVal O y) with h | h
  · exact Or.inl (map_dvd _ (IsDiscreteValuationRing.addVal_le_iff_dvd.mp h))
  · exact Or.inr (map_dvd _ (IsDiscreteValuationRing.addVal_le_iff_dvd.mp h))

theorem digitMap_injective (φ : O →+* A) {π : O} (hπ : Irreducible π)
    (hφ : Irreducible (φ π)) (T : ℕ) : Function.Injective (digitMap φ hπ hφ T) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  change Ideal.Quotient.mk (IsLocalRing.maximalIdeal A^T) (φ x)=0 at hz
  rwa [word_zero_iff hφ,← IsDiscreteValuationRing.addVal_le_iff_dvd,hφ.addVal_pow,
    ramification_one_valuation φ hπ hφ,← hπ.addVal_pow,IsDiscreteValuationRing.addVal_le_iff_dvd,
    ← word_zero_iff hπ] at hz

theorem digitMap_unit_iff (φ : O →+* A) {π : O} (hπ : Irreducible π)
    (hφ : Irreducible (φ π)) (T : ℕ) (ht : 0<T) (z : DVRWord O T) :
    IsUnit (digitMap φ hπ hφ T z) ↔ IsUnit z := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  change IsUnit (Ideal.Quotient.mk _ (φ x)) ↔ IsUnit (Ideal.Quotient.mk _ x)
  rw [dvr_word_unit_iff T ht,dvr_word_unit_iff T ht,← IsDiscreteValuationRing.addVal_eq_zero_iff,
    ← IsDiscreteValuationRing.addVal_eq_zero_iff,ramification_one_valuation φ hπ hφ]

theorem dvr_chart_card [Finite (IsLocalRing.ResidueField O)] (T : ℕ) (ht : 0<T) :
    Nat.card (Chart (DVRWord O T)) =
      Nat.card (IsLocalRing.ResidueField O)^T+Nat.card (IsLocalRing.ResidueField O)^(T-1) := by
  classical
  let f : DVRWord O T →+* IsLocalRing.ResidueField O := Ideal.Quotient.factor (Ideal.pow_le_self ht.ne')
  have hf : Function.Surjective f := Ideal.Quotient.factor_surjective _
  have hu (z : DVRWord O T) : f z = 0 ↔ ¬ IsUnit z := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [dvr_word_unit_iff T ht,← IsLocalRing.residue_ne_zero_iff_isUnit]
    change IsLocalRing.residue O x=0 ↔ ¬¬ IsLocalRing.residue O x=0
    simp
  let g := f.toAddMonoidHom
  have h := g.ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g hf).toEquiv,
    dvr_word_card] at h
  change _ = Nat.card (IsLocalRing.ResidueField O)*Nat.card {z : DVRWord O T // f z = 0} at h
  simp only [hu] at h
  change Nat.card (DVRWord O T ⊕ {z : DVRWord O T // ¬IsUnit z}) = _
  rw [Nat.card_sum,dvr_word_card]
  congr 1
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α:=IsLocalRing.ResidueField O))
  rw [← h,← pow_succ',Nat.sub_add_cancel (by omega : 1≤T)]

/-- The exact minimum number of primitive linear forms on the full digit
square. Coefficients can be taken in any ramification-one extension. -/
theorem dvr_projective_cover [Finite (IsLocalRing.ResidueField O)]
    (φ : O →+* A) {π : O} (hπ : Irreducible π) (hφ : Irreducible (φ π))
    (T : ℕ) (ht : 0<T) :
    IsLeast {n : ℕ | ∃ u v : Fin n → DVRWord A T,
        (∀ i, IsUnit (u i) ∨ IsUnit (v i)) ∧
        (∀ xy : DVRWord O T × DVRWord O T, ∃ i, planeValue (digitMap φ hπ hφ T) (u i) (v i) xy = 0)}
      (Nat.card (IsLocalRing.ResidueField O)^T+Nat.card (IsLocalRing.ResidueField O)^(T-1)) := by
  classical
  let f := digitMap φ hπ hφ T
  let C := Chart (DVRWord O T)
  have hC : Fintype.card C =
      Nat.card (IsLocalRing.ResidueField O)^T+Nat.card (IsLocalRing.ResidueField O)^(T-1) := by
    rw [← Nat.card_eq_fintype_card]; exact dvr_chart_card T ht
  let e := Fintype.equivFinOfCardEq hC
  obtain ⟨prim,cov⟩ := chart_cover_upper (dvr_word_comparable (O:=O) T)
  constructor
  · refine ⟨fun i => f (chartLine (e.symm i)).1,fun i => f (chartLine (e.symm i)).2,?_,?_⟩
    · exact fun i => (prim (e.symm i)).imp (fun h => h.map _) (fun h => h.map _)
    · intro xy
      obtain ⟨c,hc⟩ := cov xy.1 xy.2
      refine ⟨e c,?_⟩
      simpa only [Equiv.symm_apply_apply,planeValue,RingHom.id_apply,map_add,map_mul,map_zero]
        using congrArg f hc
  · rintro n ⟨u,v,hu,hv⟩
    have h := chart_cover_lower f (digitMap_injective φ hπ hφ T)
      (fun z => (digitMap_unit_iff φ hπ hφ T ht z).mp) u v hu hv
    simpa only [dvr_chart_card T ht,Nat.card_fin] using h

#print axioms chart_cover_lower
#print axioms chart_cover_upper
#print axioms dvr_word_unit_iff
#print axioms digitMap_injective
#print axioms digitMap_unit_iff
#print axioms dvr_chart_card
#print axioms dvr_projective_cover

end Paper7.SmallBall
