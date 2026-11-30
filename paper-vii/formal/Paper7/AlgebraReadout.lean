import Paper7.AlgebraCapacity

/-! Capacity of an actual scalar linear observation. The hypotheses of the
two capacity formulas are orthogonal coordinates for its multiplication
pairing. Each direction is counted exactly once, including nonunit Smith
entries for the nonzero observer. -/

namespace Paper7.AlgebraCapacity

open scoped BigOperators

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

structure ReadoutCoordinates (Λ : A →ₗ[R] R) (m : ℕ) where
  left : A ≃ₗ[R] (Fin m → R)
  right : A ≃ₗ[R] (Fin m → R)
  weight : Fin m → R
  pairing : ∀ x y : A, Λ (x*y) = ∑ i, weight i * left x i * right y i

def ReadoutTable (Λ : A →ₗ[R] R) (good : R → Prop) (n h : ℕ) : Prop :=
  ∃ (L : Fin n → Fin h → A) (B : Fin h → Fin n → A),
    (∀ i j, i ≠ j → Λ (cutValue L B i j) = 0) ∧ ∀ i, good (Λ (cutValue L B i i))

private noncomputable def indexDirections {m : ℕ} (P : Fin m → Prop) (h : ℕ) :
    (Fin h × {i // P i}) ≃ Fin (h * Nat.card {i // P i}) := by
  classical
  apply Fintype.equivFinOfCardEq
  simp [Nat.card_eq_fintype_card]

/-- Applying any scalar ring map discards all of the directions it kills.
This is an explicit factorization of the observed scalar, not a rank premise. -/
theorem factor_observed {S : Type*} [CommRing S] (φ : R →+* S)
    {Λ : A →ₗ[R] R} {m n h : ℕ} (c : ReadoutCoordinates Λ m)
    (L : Fin n → Fin h → A) (B : Fin h → Fin n → A) :
    ∃ (L' : Fin n → Fin (h * Nat.card {t // φ (c.weight t) ≠ 0}) → S)
      (B' : Fin (h * Nat.card {t // φ (c.weight t) ≠ 0}) → Fin n → S),
      ∀ i j, cutValue L' B' i j = φ (Λ (cutValue L B i j)) := by
  classical
  let P := fun t => φ (c.weight t) ≠ 0
  let E := indexDirections P h
  let l (i : Fin n) (s : Fin h × {t // P t}) := φ (c.weight s.2 * c.left (L i s.1) s.2)
  let r (s : Fin h × {t // P t}) (j : Fin n) := φ (c.right (B s.1 j) s.2)
  refine ⟨fun i t => l i (E.symm t), fun t j => r (E.symm t) j, ?_⟩
  intro i j
  calc
    _ = ∑ s : Fin h × {t // P t}, l i s * r s j :=
      E.symm.sum_comp (fun s => l i s * r s j)
    _ = ∑ s, ∑ t, φ (c.weight t) * φ (c.left (L i s) t) * φ (c.right (B s j) t) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      rw [← Fintype.sum_subtype_add_sum_subtype P (fun t => φ (c.weight t) *
        φ (c.left (L i s) t) * φ (c.right (B s j) t))]
      have hz : (∑ t : {t // ¬P t}, φ (c.weight t) *
          φ (c.left (L i s) t) * φ (c.right (B s j) t)) = 0 := by
        apply Finset.sum_eq_zero
        intro t _
        have ht : φ (c.weight t) = 0 := not_not.mp t.property
        simp [ht]
      rw [hz, add_zero]
      simp [l,r]
    _ = _ := by simp [cutValue, c.pairing, map_sum, map_mul]

/-- Use one matching pair of coordinate vectors per chosen direction and
address. The scalar diagonal is the actual Smith value. -/
theorem observed_construct {Λ : A →ₗ[R] R} {m n h : ℕ} (c : ReadoutCoordinates Λ m)
    (good : R → Prop) (hn : n ≤ h * Nat.card {t // good (c.weight t)}) :
    ReadoutTable Λ good n h := by
  classical
  let E := indexDirections (fun t => good (c.weight t)) h
  let a (i : Fin n) := E.symm (Fin.castLE hn i)
  have ainj : Function.Injective a := fun _ _ he => Fin.ext
    (congrArg (fun t : Fin (h * Nat.card {t // good (c.weight t)}) => t.val) (E.symm.injective he))
  let v (i : Fin n) (t : Fin m) : R := if t = (a i).2.val then 1 else 0
  let l (i : Fin n) := c.left.symm (v i)
  let r (i : Fin n) := c.right.symm (v i)
  obtain ⟨L,B,hg⟩ := gated (fun i => (a i).1) l r
  have hpair (i j : Fin n) : Λ (l i * r j) =
      if (a i).2 = (a j).2 then c.weight (a i).2 else 0 := by
    rw [c.pairing]
    simp only [l,r,LinearEquiv.apply_symm_apply,v, mul_ite, mul_one, mul_zero]
    by_cases ht : (a i).2 = (a j).2
    · simp [ht]
    · have hh : (a j).2.val ≠ (a i).2.val := fun he => ht (Subtype.ext he.symm)
      simp [ht, hh]
  refine ⟨L,B,?_,?_⟩
  · intro i j hij
    rw [hg]
    split_ifs with he
    · rw [hpair, if_neg (fun ht => hij (ainj (Prod.ext he ht)))]
    · exact map_zero _
  · intro i
    simpa [hg, hpair] using (a i).2.property

private theorem one_ideal_generator [IsPrincipalIdealRing R] (I : Ideal R) :
    GeneratedByIndex I (Fin 1) := by
  refine ⟨fun _ => Submodule.IsPrincipal.generator I,
    fun _ => Submodule.IsPrincipal.generator_mem I, ?_⟩
  intro x hx
  obtain ⟨c,hc⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp hx
  exact ⟨fun _ => c, by simpa using hc⟩

theorem observed_nonzero_iff {K : Type*} [Field K] {p : ℕ} (w : CoefficientWord R K p)
    {Λ : A →ₗ[R] R} {m : ℕ} (c : ReadoutCoordinates Λ m) (n h : ℕ) :
    ReadoutTable Λ (fun x => x ≠ 0) n h ↔ n ≤ h * Nat.card {t // c.weight t ≠ 0} := by
  constructor
  · rintro ⟨L,B,ho,hd⟩
    letI := principal_of_field_quotient 2 w.red w.onto w.kernel p w.truncates
    obtain ⟨L',B',hf⟩ := factor_observed (RingHom.id R) c L B
    have hb := strict_diagonal_bound w.red
      (fun x hx => isUnit_of_nilpotent_kernel 2 w.red w.onto w.kernel ⟨p,w.truncates⟩ x
        (isUnit_iff_ne_zero.mpr hx)) one_ideal_generator L' B'
      (fun i j hne => (hf i j).trans (ho i j hne))
      (fun i hz => hd i ((hf i i).symm.trans hz))
    simpa using hb
  · exact observed_construct c (fun x : R => x ≠ 0)

theorem observed_unit_iff {K : Type*} [Field K] {p : ℕ} (w : CoefficientWord R K p)
    {Λ : A →ₗ[R] R} {m : ℕ} (c : ReadoutCoordinates Λ m) (n h : ℕ) :
    ReadoutTable Λ IsUnit n h ↔ n ≤ h * Nat.card {t // IsUnit (c.weight t)} := by
  constructor
  · rintro ⟨L,B,ho,hd⟩
    obtain ⟨L',B',hf⟩ := factor_observed w.red c L B
    have hb := strict_diagonal_bound (RingHom.id K) (fun x hx => isUnit_iff_ne_zero.mpr hx)
      one_ideal_generator L' B'
      (fun i j hne => (hf i j).trans (by rw [ho i j hne, map_zero]))
      (fun i hz => ((hd i).map w.red).ne_zero ((hf i i).symm.trans hz))
    have heq : (fun t => w.red (c.weight t) ≠ 0) = (fun t => IsUnit (c.weight t)) := by
      funext t; apply propext
      exact ⟨fun hx => isUnit_of_nilpotent_kernel 2 w.red w.onto w.kernel ⟨p,w.truncates⟩ _
        (isUnit_iff_ne_zero.mpr hx), fun hx => (hx.map w.red).ne_zero⟩
    simpa [heq] using hb
  · exact observed_construct c _

#print axioms factor_observed
#print axioms observed_construct
#print axioms observed_nonzero_iff
#print axioms observed_unit_iff

end Paper7.AlgebraCapacity
