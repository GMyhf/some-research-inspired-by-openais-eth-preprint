import Paper7.AlgebraDvrDigits
import Paper7.AlgebraFractionalErrors

/-! Finite-precision adaptive extraction for true fraction-field shadows.
The execution may inspect arbitrary digits and change its trace. Its
only semantic hypotheses are pointwise shadow agreement and correctness. -/

namespace Paper7.SmallBall

open scoped BigOperators

theorem chance_mono {X : Type*} [Fintype X] {P Q : X → Prop} (h : ∀ x, P x → Q x) :
    chance P ≤ chance Q := by
  rw [chance_mass,chance_mass]
  exact div_le_div_of_nonneg_right (by exact_mod_cast mass_mono h) (Nat.cast_nonneg _)

/-- Finite union bound, including the actual sample selector. -/
theorem selected_cover {X ι : Type*} [Fintype X] [Nonempty X] [Fintype ι]
    (sel : X → ι) (E : ι → X → Prop) (hc : ∀ x, E (sel x) x)
    (B : ℚ) (hb : ∀ i, chance (E i) ≤ B) : 1 ≤ (Fintype.card ι : ℚ)*B := by
  classical
  have h1 (x : X) : (1 : ℚ) ≤ ∑ i, (mark (E i x) : ℚ) := by
    have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => (mark (E i x) : ℚ))
      (fun i _ => Nat.cast_nonneg _) (Finset.mem_univ (sel x))
    simpa only [mark,hc,ite_true,Nat.cast_one] using h
  calc
    1 = avg (fun _ : X => (1 : ℚ)) := (avg_const _).symm
    _ ≤ avg (fun x : X => ∑ i, (mark (E i x) : ℚ)) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h1 x)) (Nat.cast_nonneg _)
    _ = ∑ i, chance (E i) := by
      simp only [avg,chance,div_eq_mul_inv,← Finset.sum_mul]
      rw [Finset.sum_comm]
    _ ≤ ∑ _i : ι, B := Finset.sum_le_sum (fun i _ => hb i)
    _ = _ := by simp

variable {O A K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Finite (IsLocalRing.ResidueField O)] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Algebra A K] [IsFractionRing A K]

/-- Every genuinely bad tensor has a kernel-derived bad-set cap, even
when some coefficients have poles. -/
theorem bad_fractional_trace (φ : O →+* A) {π : O} (hπ : Irreducible π)
    (hφ : Irreducible (φ π)) (T b k pr : ℕ) (ms : List ℕ) (hp : b*ms.length+k+T ≤ pr)
    (lift : DVRWord O T → O)
    (hlift : ∀ z, Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^T) (lift z) = z)
    (c : Indices ms → K) (bad : ∃ j, ¬DivAt (φ π) (k+1) (c j)) :
    chance (fun x => DivAt (φ π) pr (eval (fun z => algebraMap A K ((φ π)^b*φ (lift z))) ms c x))
      ≤ exactTail (Nat.card (IsLocalRing.ResidueField O) : ℚ)⁻¹ ms.length T := by
  obtain ⟨p,a,ha,hc,hbad⟩ := normalize_fractional_error (φ π) (k+1) c bad
  let mkA := Ideal.Quotient.mk (IsLocalRing.maximalIdeal A^T)
  let f := digitMap φ hπ hφ T
  have hm (z : DVRWord O T) : mkA (φ (lift z)) = f z := by
    calc
      _ = f ((Ideal.Quotient.mk _) (lift z)) := rfl
      _ = f z := congrArg _ (hlift z)
  have hpiv : mkA (a p) = 1 := by rw [ha,map_one]
  refine le_trans (chance_mono (Q:=fun x => eval f ms (fun i => mkA (a i)) x = 0) ?_)
    (dvr_small_ball φ hπ hφ T lift hlift ms _ p hpiv)
  intro x hx
  rw [eval_normalized _ ms a c p b hc] at hx
  have h0 := normalized_precision hφ k (b*ms.length) T pr hp (c p) hbad _ hx
  have hred := (word_zero_iff hφ T _).mpr h0
  change mkA (eval (fun z => φ (lift z)) ms a x) = 0 at hred
  rw [map_eval] at hred
  simpa only [hm] using hred

/-- Adaptive extraction in the stated precision notation. The trace
index type is exactly the realized trace family (surjectivity). The
witness is returned with an input that really follows it. P and H are
actual set-multilinear coefficient tables evaluated on every test point. -/
theorem adaptive_fractional_extraction {ι : Type*} [Fintype ι]
    (φ : O →+* A) {π : O} (hπ : Irreducible π) (hφ : Irreducible (φ π))
    (T b h pr : ℕ) (hh : 0 < h) (ms : List ℕ) (hp : b*ms.length+(h-1)+T ≤ pr)
    (lift : DVRWord O T → O)
    (hlift : ∀ z, Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^T) (lift z) = z)
    (P : ι → Indices ms → K) (H : Indices ms → A)
    (sel : Inputs (DVRWord O T) ms → ι) (realized : Function.Surjective sel)
    (out : Inputs (DVRWord O T) ms → K)
    (shadow : ∀ x, DivAt (φ π) pr
      (eval (fun z => algebraMap A K ((φ π)^b*φ (lift z))) ms (P (sel x)) x-out x))
    (correct : ∀ x, DivAt (φ π) pr
      (out x - algebraMap A K (eval (fun z => (φ π)^b*φ (lift z)) ms H x)))
    (budget : (Fintype.card ι : ℚ)*exactTail (Nat.card (IsLocalRing.ResidueField O) : ℚ)⁻¹
      ms.length T < 1) :
    ∃ (r : ι) (_ : ∃ x, sel x = r), ∀ j, ∃ a : A,
      P r j = algebraMap A K (H j+(φ π)^h*a) := by
  classical
  let g (z : DVRWord O T) := (φ π)^b*φ (lift z)
  let E (r : ι) (j : Indices ms) := P r j-algebraMap A K (H j)
  let C (r : ι) (x : Inputs (DVRWord O T) ms) :=
    DivAt (φ π) pr (eval (fun z => algebraMap A K (g z)) ms (E r) x)
  have cov (x) : C (sel x) x := by
    obtain ⟨a,ha⟩ := shadow x
    obtain ⟨d,hd⟩ := correct x
    refine ⟨a+d,?_⟩
    change eval (fun z => algebraMap A K (g z)) ms (fun i => P (sel x) i-algebraMap A K (H i)) x = _
    rw [eval_sub,← map_eval (algebraMap A K) g ms H,mul_add,map_add,← ha,← hd]
    dsimp only [g]
    abel
  have hgood : ∃ r, ∀ j, DivAt (φ π) h (E r j) := by
    by_contra! hbad
    have hm : ∀ r, chance (C r) ≤ exactTail (Nat.card (IsLocalRing.ResidueField O) : ℚ)⁻¹ ms.length T := by
      intro r
      apply bad_fractional_trace φ hπ hφ T b (h-1) pr ms hp lift hlift (E r)
      simpa only [Nat.sub_add_cancel (by omega : 1≤h)] using hbad r
    exact budget.not_ge (selected_cover sel C cov _ hm)
  obtain ⟨r,hr⟩ := hgood
  refine ⟨r,realized r,?_⟩
  intro j
  obtain ⟨a,ha⟩ := hr j
  refine ⟨a,?_⟩
  rw [map_add,← ha]
  dsimp only [E]
  abel

#print axioms selected_cover
#print axioms bad_fractional_trace
#print axioms adaptive_fractional_extraction

end Paper7.SmallBall
