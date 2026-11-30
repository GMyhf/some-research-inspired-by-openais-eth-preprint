import Paper7.AlgebraReadoutExamples
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Powerset

/-! Algebraic consequences for actual cut tables, including survivors
after arbitrary quotient maps and the valuation-sensitive triangular cost. -/

namespace Paper7.AlgebraCapacity

open scoped BigOperators

theorem triangular_field_bound {F : Type*} [Field F] {n h : ℕ}
    (L : Matrix (Fin n) (Fin h) F) (B : Matrix (Fin h) (Fin n) F)
    (ht : ∀ i j, j < i → cutValue L B i j = 0) (hn : ∀ i, cutValue L B i i ≠ 0) :
    n ≤ h := by
  classical
  have htri : (L*B).BlockTriangular id := fun i j hj => ht i j hj
  have hdet : IsUnit (L*B).det := by
    rw [Matrix.det_of_upperTriangular htri]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => hn i))
  have hu := (L*B).rank_of_isUnit ((L*B).isUnit_iff_isUnit_det.mpr hdet)
  simpa [hu] using (Matrix.rank_mul_le_left L B).trans L.rank_le_width

/-- Every surviving subdiagonal of a quotient word can be counted using the
target ring's two dimensions, even if the input ring is unrelated. -/
theorem quotient_survivor_bound {R D K : Type*} [CommRing R] [CommRing D] [Field K]
    {p ell n h : ℕ} (w : CoefficientWord D K p) (hl : 0 < ell)
    (φ : R →+* Jet D ell) (L : Fin n → Fin h → R) (B : Fin h → Fin n → R)
    (hoff : ∀ i j, i ≠ j → φ (cutValue L B i j) = 0) :
    Nat.card {i // φ (cutValue L B i i) ≠ 0} ≤ h*min p ell := by
  classical
  let T := {i // φ (cutValue L B i i) ≠ 0}
  let e := (Fintype.equivFinOfCardEq (show Fintype.card T = Nat.card T by simp [Nat.card_eq_fintype_card])).symm
  apply (jet_equality_iff w hl _ _).mp
  refine ⟨fun i s => φ (L (e i).1 s), fun s j => φ (B s (e j).1), ?_,?_⟩
  · intro i j hij
    have hh : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
    simpa [cutValue,map_sum,map_mul] using hoff _ _ hh
  · intro i
    simpa [cutValue,map_sum,map_mul] using (e i).2

/-- Restrict actual subset support to a fixed cardinality layer. -/
theorem subset_layer_bound {D K : Type*} [CommRing D] [Field K] {p ell k h : ℕ}
    (w : CoefficientWord D K p) (hl : 0 < ell) (a : ℕ)
    (L : Finset (Fin k) → Fin h → Jet D ell) (B : Fin h → Finset (Fin k) → Jet D ell)
    (hs : ∀ U V, cutValue L B U V ≠ 0 ↔ U ⊆ V) : k.choose a ≤ h*min p ell := by
  classical
  let T := Finset.univ.powersetCard a (α := Fin k)
  have hcard : Fintype.card T = k.choose a := by simp [T]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  have hc (i : Fin (k.choose a)) : (e i).val.card = a := (Finset.mem_powersetCard.mp (e i).2).2
  apply (jet_equality_iff w hl _ _).mp
  refine ⟨fun i s => L (e i).1 s, fun s j => B s (e j).1,?_,?_⟩
  · intro i j hij
    by_contra hn
    have hle := (hs _ _).mp hn
    exact hij (e.injective (Subtype.ext <| Finset.eq_of_subset_of_card_le hle (by simp [hc])))
  · intro i
    exact (hs _ _).mpr (Finset.Subset.refl _)

private theorem binmul_digits (p : ℕ) (x : ZMod (2^p)) (hx : x ≠ 0) :
    Function.Injective (fun t : Fin (2^(p-padicValNat 2 x.val)) => x*(t.val : ZMod (2^p))) := by
  classical
  let v := x.val.factorization 2
  let u := x.val / 2^v
  have hxv : x.val ≠ 0 := fun h => hx ((ZMod.natCast_zmod_val x).symm.trans (by rw [h]; simp))
  have hxu : 2^v*u = x.val := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hu : IsUnit (u : ZMod (2^p)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((Nat.coprime_ordCompl Nat.prime_two hxv).symm.pow_right _)
  have hxcast : x = (2^v : ℕ)*(u : ZMod (2^p)) := by
    rw [← Nat.cast_mul,hxu,ZMod.natCast_zmod_val]
  have hvp : v < p := by
    by_contra! hv
    have hd : 2^p ∣ x.val := dvd_trans (pow_dvd_pow 2 hv) ⟨u,hxu.symm⟩
    exact (Nat.not_le_of_gt (ZMod.val_lt x)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hxv) hd)
  intro a b hab
  dsimp only at hab
  have ha0 (z : ℕ) := congrArg (fun q : ZMod (2^p) => q*(z : ZMod (2^p))) hxcast
  have hab0 := (ha0 a.val).symm.trans (hab.trans (ha0 b.val))
  have hab' : ((2^v * a.val : ℕ) : ZMod (2^p)) = ((2^v * b.val : ℕ) : ZMod (2^p)) := by
    apply hu.mul_left_injective
    simpa only [Nat.cast_mul,mul_assoc,mul_comm,mul_left_comm] using hab0
  have hlt (j : Fin (2^(p-padicValNat 2 x.val))) : 2^v*j.val < 2^p := by
    calc
      _ < 2^v * 2^(p-v) := Nat.mul_lt_mul_of_pos_left (by simp [v,Nat.factorization_def _ Nat.prime_two]) (Nat.two_pow_pos _)
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hvp.le]
  have he : 2^v*a.val = 2^v*b.val := by
    exact (ZMod.val_natCast_of_lt (hlt a)).symm.trans ((congrArg ZMod.val hab').trans (ZMod.val_natCast_of_lt (hlt b)))
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) he)

theorem binary_triangular_valuation_bound {p n h : ℕ}
    (L : Fin n → Fin h → ZMod (2^p)) (B : Fin h → Fin n → ZMod (2^p))
    (ht : ∀ i j, j < i → cutValue L B i j = 0) (hn : ∀ i, cutValue L B i i ≠ 0) :
    (∑ i, (p-padicValNat 2 (cutValue L B i i).val)) ≤ p*h := by
  classical
  have hc := triangular_alphabet_bound L B
    (fun i => Fin (2^(p-padicValNat 2 (cutValue L B i i).val)))
    (fun _ t => (t.val : ZMod (2^p))) ht (fun i => binmul_digits p _ (hn i))
  simp only [Fintype.card_fin,ZMod.card,Finset.prod_pow_eq_pow_sum,← pow_mul] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

/-- Exact readout word economics for e coordinates per scalar coefficient
direction. It specializes to e=1 for the coefficient sum. -/
theorem least_linear_word_cost (e n h : ℕ) (he : 0 < e) (hn : 0 < n) (hh : 0 < h) :
    IsLeast {b : ℕ | ∃ p ell : ℕ, 0<p ∧ 0<ell ∧ n≤h*(e*ell) ∧ b=e*p*ell}
      (e*(n ⌈/⌉ (h*e))) := by
  have hhe := Nat.mul_pos hh he
  have hreq : n ≤ (h*e)*(n ⌈/⌉ (h*e)) := (ceilDiv_le_iff_le_mul hhe).mp le_rfl
  have hpos : 0 < n ⌈/⌉ (h*e) := by
    by_contra! hz
    rw [Nat.le_zero.mp hz,mul_zero] at hreq
    omega
  refine ⟨⟨1,_,by decide,hpos,by simpa [Nat.mul_assoc] using hreq,by simp⟩,?_⟩
  rintro b ⟨p,ell,hp,_,hc,rfl⟩
  have hsmall := (ceilDiv_le_iff_le_mul hhe).mpr (by simpa [Nat.mul_assoc] using hc : n ≤ h*e*ell)
  calc
    _ ≤ e*ell := Nat.mul_le_mul_left _ hsmall
    _ = (e*1)*ell := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)

#print axioms triangular_field_bound
#print axioms quotient_survivor_bound
#print axioms subset_layer_bound
#print axioms binary_triangular_valuation_bound
#print axioms least_linear_word_cost

end Paper7.AlgebraCapacity
