import Paper7.AlgebraProjectiveCover
import Paper7.AlgebraFractionalErrors

/-! The exact two-coordinate adaptive cover lifted all the way to the
actual rational raw-coordinate linear traces, including achievability. -/

namespace Paper7.SmallBall

variable {O A K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K] [Algebra A K] [IsFractionRing A K]

def rawPlane {S : Type*} (g : S → A) (π : A) (b : ℕ) (u v : K) (xy : S×S) : K :=
  algebraMap A K (π^b)*(algebraMap A K (g xy.1)*u+algebraMap A K (g xy.2)*v)

private theorem primitive_of_fractional_line (φ : O →+* A) {π : O} (hπ : Irreducible π)
    (hφ : Irreducible (φ π)) (T b k : ℕ) (lift : DVRWord O T → O)
    (hlift : ∀ z, Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^T) (lift z) = z)
    (u v : K) (hb : ¬ DivAt (φ π) (k+1) u ∨ ¬ DivAt (φ π) (k+1) v) :
    ∃ a d : DVRWord A T, (IsUnit a ∨ IsUnit d) ∧ ∀ xy,
      DivAt (φ π) (b+k+T) (rawPlane (fun z => φ (lift z)) (φ π) b u v xy) →
      planeValue (digitMap φ hπ hφ T) a d xy = 0 := by
  let c : Bool → K := fun z => if z then v else u
  have hbad : ∃ i, ¬DivAt (φ π) (k+1) (c i) := hb.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨p,a,ha,hc,hpivot⟩ := normalize_fractional_error (φ π) (k+1) c hbad
  let mkA := Ideal.Quotient.mk (IsLocalRing.maximalIdeal A^T)
  refine ⟨mkA (a false),mkA (a true),?_,?_⟩
  · cases p <;> simp [ha]
  · intro xy hxy
    let w := φ (lift xy.1)*a false + φ (lift xy.2)*a true
    have he : rawPlane (fun z => φ (lift z)) (φ π) b u v xy =
        algebraMap A K ((φ π)^b)*c p*algebraMap A K w := by
      have hu : u = algebraMap A K (a false)*c p := hc false
      have hv : v = algebraMap A K (a true)*c p := hc true
      simp only [rawPlane,w,map_add,map_mul,hu,hv]; ring
    rw [he] at hxy
    have hd := normalized_precision hφ k b T _ le_rfl (c p) hpivot w hxy
    have hm (z : DVRWord O T) : digitMap φ hπ hφ T z = mkA (φ (lift z)) := by
      exact (congrArg (digitMap φ hπ hφ T) (hlift z)).symm
    simpa only [planeValue,hm,w,map_add,map_mul] using (word_zero_iff hφ T w).mpr hd

private theorem scaled_unit_bad {π : A} (hπ : Irreducible π) (k : ℕ) (u : A) (hu : IsUnit u) :
    ¬DivAt π (k+1) (algebraMap A K (π^k*u)) := by
  rintro ⟨v,hv⟩
  have hd : π^(k+1) ∣ π^k*u := ⟨v,IsFractionRing.injective A K hv⟩
  rw [← IsDiscreteValuationRing.addVal_le_iff_dvd,IsDiscreteValuationRing.addVal_mul,
    hπ.addVal_pow,hπ.addVal_pow,IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hu,add_zero] at hd
  exact (Nat.not_succ_le_self k) (by exact_mod_cast hd)

/-- At precision b+h-1+T the minimum number of genuinely bad raw linear
shadows covering the entire input square is q^T+q^(T-1), with h=k+1. -/
theorem sharp_two_coordinate_traces [Finite (IsLocalRing.ResidueField O)]
    (φ : O →+* A) {π : O} (hπ : Irreducible π) (hφ : Irreducible (φ π))
    (T b k : ℕ) (ht : 0<T) (lift : DVRWord O T → O)
    (hlift : ∀ z, Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^T) (lift z) = z) :
    IsLeast {n : ℕ | ∃ u v : Fin n → K,
      (∀ i, ¬DivAt (φ π) (k+1) (u i) ∨ ¬DivAt (φ π) (k+1) (v i)) ∧
      ∀ xy : DVRWord O T × DVRWord O T, ∃ i, DivAt (φ π) (b+k+T)
        (rawPlane (fun z => φ (lift z)) (φ π) b (u i) (v i) xy)}
      (Nat.card (IsLocalRing.ResidueField O)^T+Nat.card (IsLocalRing.ResidueField O)^(T-1)) := by
  classical
  have charts := dvr_projective_cover φ hπ hφ T ht
  let mkA := Ideal.Quotient.mk (IsLocalRing.maximalIdeal A^T)
  have hm (z : DVRWord O T) : digitMap φ hπ hφ T z = mkA (φ (lift z)) :=
    (congrArg (digitMap φ hπ hφ T) (hlift z)).symm
  constructor
  · obtain ⟨a,d,hprim,hcov⟩ := charts.1
    choose A₀ hA using fun i => Ideal.Quotient.mk_surjective (a i)
    choose D₀ hD using fun i => Ideal.Quotient.mk_surjective (d i)
    refine ⟨fun i => algebraMap A K ((φ π)^k*A₀ i),fun i => algebraMap A K ((φ π)^k*D₀ i),?_,?_⟩
    · intro i
      rcases hprim i with hu | hu
      · exact Or.inl (scaled_unit_bad hφ k _ ((dvr_word_unit_iff T ht _).mp (hA i ▸ hu)))
      · exact Or.inr (scaled_unit_bad hφ k _ ((dvr_word_unit_iff T ht _).mp (hD i ▸ hu)))
    · intro xy
      obtain ⟨i,hi⟩ := hcov xy
      let w := φ (lift xy.1)*A₀ i+φ (lift xy.2)*D₀ i
      have hw : mkA w = 0 := by
        have hA0 : mkA (A₀ i) = a i := hA i
        have hD0 : mkA (D₀ i) = d i := hD i
        simpa only [w,map_add,map_mul,hA0,hD0,planeValue,hm] using hi
      obtain ⟨s,hs⟩ := (word_zero_iff hφ T w).mp hw
      refine ⟨i,s,?_⟩
      calc
        _ = algebraMap A K ((φ π)^(b+k)*w) := by
          simp only [rawPlane,w,pow_add,map_add,map_mul]; ring
        _ = _ := by simp only [hs,pow_add,mul_assoc]
  · rintro n ⟨u,v,hbad,hcover⟩
    choose a d hp hc using fun i => primitive_of_fractional_line φ hπ hφ T b k lift hlift (u i) (v i) (hbad i)
    exact charts.2 ⟨a,d,hp,fun xy => (hcover xy).imp (fun i hi => hc i xy hi)⟩

#print axioms sharp_two_coordinate_traces

end Paper7.SmallBall
