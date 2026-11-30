import Paper7.AlgebraCanonicalSmith

/-! Smith exponents and exact factorization widths for the matrix of
actual canonical representatives, in coefficient and jet word algebras. -/

namespace Paper7.CanonicalLift

open AlgebraCapacity Filtered
open scoped BigOperators Matrix

variable {R K S : Type*} [CommRing R] [Field K] [CommRing S]

def selectedMatrix (R : Type*) [CommRing R] (h b : ℕ) : Matrix (Fin (q h)) (Fin (q h)) R :=
  fun i j => raw h b (selected h i) (selected h j)

theorem selectedMatrix_eq (h b : ℕ) : selectedMatrix R h b=scaled R (q h) ((2:R)^beta h b) := by
  ext i j
  simp only [selectedMatrix,selected_raw,scaled,cyclic,a,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
    Nat.cast_one,Nat.cast_ofNat]

private theorem cyclic_smith_pos (φ : R →+* K) (h₂ : (2:K)=0) (detect : ∀x, φ x≠0 → IsUnit x)
    (N : ℕ) (hN : 0<N) (s : R) : ∃ t : RectSmith (scaled R N s),
      ∃ e : Fin t.k ≃ Fin N, ∀ i, t.weight i =
        if (e i).val=0 then s else -(s*(2*(N : R)*(N : R))) := by
  cases N with
  | zero => omega
  | succ n =>
    obtain ⟨t,e,hw⟩ := cyclic_smith φ h₂ detect n s
    refine ⟨t,e,fun i => ?_⟩
    rw [hw]; by_cases hh : e i=0
    · simp [hh]
    · have hval : (e i).val ≠ 0 := fun hz => hh (Fin.ext hz)
      rw [if_neg hh,if_neg hval]

theorem selected_smith (φ : R →+* K) (h₂ : (2:K)=0) (detect : ∀x, φ x≠0 → IsUnit x)
    (h b : ℕ) : ∃ t : RectSmith (selectedMatrix R h b), ∃ e : Fin t.k ≃ Fin (q h),
      ∀ i, t.weight i = if (e i).val=0 then (2:R)^beta h b else -(2:R)^creation h b := by
  rw [selectedMatrix_eq]
  obtain ⟨t,e,hw⟩ := cyclic_smith_pos φ h₂ detect (q h) (Nat.two_pow_pos _) ((2:R)^beta h b)
  have hp : (2:R)^beta h b*(2*(q h : R)*(q h : R))=(2:R)^creation h b := by
    have hh : creation h b=beta h b+(h+h+1) := by dsimp [creation,beta]; omega
    rw [hh,pow_add,pow_succ,pow_add]
    simp [q,mul_comm,mul_left_comm,mul_assoc]
  exact ⟨t,e,fun i => by rw [hw,hp]⟩

theorem coefficient_detect {p : ℕ} (w : CoefficientWord R K p) (x : R) (hx : w.red x≠0) : IsUnit x :=
  isUnit_of_nilpotent_kernel 2 w.red w.onto w.kernel ⟨p,w.truncates⟩ x (isUnit_iff_ne_zero.mpr hx)

theorem coefficient_two {p : ℕ} (w : CoefficientWord R K p) : (2:K)=0 := by
  have h := congrArg w.red w.truncates
  rw [map_pow,map_ofNat,map_zero] at h
  by_contra hh
  exact (pow_ne_zero _ hh) h

theorem coefficient_visible {p : ℕ} (w : CoefficientWord R K p) (s : ℕ) : (2:R)^s≠0 ↔ s<p := by
  constructor
  · intro h; exact lt_of_not_ge (fun hs => h (pow_eq_zero_of_le hs w.truncates))
  · intro h hz; exact w.lastNonzero (pow_eq_zero_of_le (by omega) hz)

noncomputable def width (h b p : ℕ) := if creation h b<p then q h else if beta h b<p then 1 else 0

private theorem single_count {N : ℕ} (hN : 0<N) : Nat.card {i : Fin N // i.val=0}=1 := by
  classical
  have e : {i : Fin N // i.val=0} ≃ Unit :=
    { toFun := fun _ => (), invFun := fun _ => ⟨⟨0,hN⟩,rfl⟩,
      left_inv := fun i => Subtype.ext (Fin.ext i.2.symm), right_inv := fun _ => rfl }
  rw [Nat.card_congr e]; simp

theorem coefficient_rank {p : ℕ} (w : CoefficientWord R K p) (h b : ℕ) :
    IsLeast {k | Factors (selectedMatrix R h b) k} (width h b p) := by
  classical
  obtain ⟨t,e,hw⟩ := selected_smith w.red (coefficient_two w) (coefficient_detect w) h b
  letI := principal_of_field_quotient 2 w.red w.onto w.kernel p w.truncates
  have hd := diagonal_least w.red (coefficient_detect w) t.weight
  have hf : {k | Factors (selectedMatrix R h b) k}={k | Factors (Matrix.diagonal t.weight) k} := by
    ext k
    exact (congrArg (fun X => Factors X k) t.full_decomposition).to_iff.trans (factors_split_iff _ _ _ _ t.outer_left_inverse t.inner_right_inverse _)
  rw [hf]
  convert hd using 1
  have hi i : t.weight i≠0 ↔ (if (e i).val=0 then beta h b else creation h b)<p := by
    rw [hw]; split <;> simp [coefficient_visible w]
  let W (i : Fin (q h)) := (if i.val=0 then beta h b else creation h b)<p
  have hcard : Nat.card {i // t.weight i≠0}=Nat.card {i // W i} :=
    Nat.card_congr (e.subtypeEquiv (fun i => hi i))
  rw [hcard]
  have hbc : beta h b ≤ creation h b := by dsimp [beta,creation]; omega
  by_cases hc : creation h b<p
  · have hb : beta h b<p := lt_of_le_of_lt hbc hc
    have all i : W i := by dsimp [W]; split <;> assumption
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv all)]
    simp [width,hc]
  · by_cases hb : beta h b<p
    · have all i : W i ↔ i.val=0 := by dsimp [W]; split <;> simp_all
      rw [Nat.card_congr (Equiv.subtypeEquivRight all),single_count (N:=q h) (Nat.two_pow_pos _)]
      simp [width,hc,hb]
    · have all i : ¬W i := by dsimp [W]; split <;> assumption
      letI : IsEmpty {i // W i} := ⟨fun u => all _ u.2⟩
      simp [width,hc,hb]

theorem selected_map (φ : R→+*S) (h b : ℕ) : (selectedMatrix R h b).map φ=selectedMatrix S h b := by
  ext; simp [selectedMatrix]

theorem selected_factor_map (φ : R→+*S) {h b k : ℕ} (hf : Factors (selectedMatrix R h b) k) :
    Factors (selectedMatrix S h b) k := by
  obtain ⟨L,U,he⟩ := hf
  exact ⟨L.map φ,U.map φ,by rw [←selected_map φ,he,Matrix.map_mul]⟩

theorem jet_rank {p ell : ℕ} (w : CoefficientWord R K p) (hl : 0<ell) (h b : ℕ) :
    IsLeast {k | Factors (selectedMatrix (Jet R ell) h b) k} (width h b p) := by
  let f : R→+*Jet R ell := AdjoinRoot.of _
  let g : Jet R ell→+*R := jetConstant hl
  have hr := coefficient_rank w h b
  exact ⟨selected_factor_map f hr.1,fun _ hk => hr.2 (selected_factor_map g hk)⟩

theorem one_bit_jump (h b : ℕ) : width h b (creation h b)=1 ∧
    ∀ p, creation h b<p → width h b p=q h := by
  have hh : beta h b<creation h b := by dsimp [beta,creation]; omega
  constructor
  · simp [width,hh]
  · intro p hp; simp [width,hp]

#print axioms selected_smith
#print axioms coefficient_rank
#print axioms jet_rank
#print axioms one_bit_jump

end Paper7.CanonicalLift
