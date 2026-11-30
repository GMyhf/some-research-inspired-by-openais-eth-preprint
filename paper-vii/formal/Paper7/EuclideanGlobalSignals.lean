import Paper7.EuclideanPlacedPrices
import Paper7.ExternalFiniteAlphabets
import Paper7.AlgebraWordANF

/-! G5 with one fixed physical price over F₂, including every finite
placement in the real Hilbert space and every actual finite-alphabet run. -/

noncomputable section

namespace Paper7.CitedEuclidean

open SignalPrice MaskRank
open scoped BigOperators Classical

variable {I : Type} [Fintype I]

def Point.signal (φ : Point F₂ I) : Spectral I where
  value := φ.value
  nonneg := φ.nonneg
  zero := φ.zero
  unit := φ.unit
  restrict := φ.restrict
  product := φ.product
  blocks := φ.blocks

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Placed F₂ H)

def fixedPoint (x : I → H) (varies : ∃ i j, x i ≠ x j) : Point F₂ I :=
  (P.normalized x varies).choose

theorem fixed_evaluates (x : I → H) (varies : ∃ i j, x i ≠ x j)
    (A : Format I) (T : Array A) (nonzero : T ≠ 0) :
    P.price x A T = P.width.value (Finset.univ.image x) * Real.logb 2 ((fixedPoint P x varies).value A T) :=
  (P.normalized x varies).choose_spec A T nonzero

variable [Nonempty I] [DecidableEq I]

omit [DecidableEq I] in
theorem width_positive (x : I → H) (varies : ∃ i j, x i ≠ x j) :
    0 < P.width.value (Finset.univ.image x) := by
  obtain ⟨i,j,h⟩ := varies
  exact (dist_pos.mpr h).trans_le (P.diam_le x i j)

omit [Fintype I] [Nonempty I] in
theorem shared_nonzero (A : Axis) (U : Finset I) (ha : 0 < Fintype.card A.ix) :
    shared (K := F₂) A U ≠ 0 := by
  let a := Classical.choice (Fintype.card_pos_iff.mp ha)
  intro hz
  have evaluated : shared (K := F₂) A U (fun _ _ => a) = 1 := by
    unfold shared
    exact if_pos ⟨a,fun _ _ => rfl⟩
  exact one_ne_zero (evaluated.symm.trans (congrFun hz _))

omit [Nonempty I] in
theorem binary_shared (A : Axis) (U : Finset I) : copyTable A U = shared (K := F₂) A U := by
  funext z
  by_cases common : ∃ a : A.ix, ∀ (i : I) (hi : i ∈ U), z i hi = a
  · simp [copyTable,shared,common]
  · simp [copyTable,shared,common]

def signalCopies (x : I → H) (varies : ∃ i j, x i ≠ x j) : CopyPrices I where
  toSpectral := (fixedPoint P x varies).signal
  width U := P.width.value (U.image x)
  positive := width_positive P x varies
  copy A U ha hu := by
    let φ := fixedPoint P x varies
    have positive : 0 < φ.value (ports A U) (shared A U) :=
      zero_lt_one.trans_le (φ.one_le _ _ (shared_nonzero A U ha))
    have both := (fixed_evaluates P x varies _ _ (shared_nonzero A U ha)).symm.trans
      (P.sharedLabel x A U ha hu)
    change φ.value (ports A U) (copyTable A U) = _
    rw [binary_shared, ← both, mul_div_cancel_left₀ _ (width_positive P x varies).ne']
    exact (Real.rpow_logb (by norm_num : 0 < (2:ℝ)) (by norm_num : (2:ℝ) ≠ 1) positive).symm

theorem singleton_width (a : H) : P.width.value {a} = 0 := by
  have h := P.sharedLabel (fun _ : Unit => a) (finAxis 2) Finset.univ (by decide)
    Finset.univ_nonempty
  rw [P.collapsed, Finset.image_const Finset.univ_nonempty] at h
  simpa [finAxis, EuclideanCuts.logDim] using h.symm

omit [Nonempty I] [DecidableEq I] in
theorem constant_height (a : H) (A : Format I) (T : Array A) :
    height P (fun _ : I => a) A T = if T = 0 then ⊥ else 0 := by
  simp [height, P.collapsed]

omit [Nonempty I] [DecidableEq I] in
/-- The shared input of two factors is retained in the matching-entry product. -/
theorem original_eight (x : I → H) (varies : ∃ i j, x i ≠ x j)
    {A : Format I} {J : Type} (U : Finset J) (T : J → Array A) (a b : Array A) :
    let φ := (fixedPoint P x varies).signal
    φ.value A (∑ j ∈ U,T j) ≤ ∑ j ∈ U,φ.value A (T j) ∧
      φ.value A (a * b) ≤ φ.value A a * φ.value A b :=
  ⟨sum_bound _ U T, matching _ a b⟩

omit [Nonempty I] [DecidableEq I] in
theorem original_nine (x : I → H) (varies : ∃ i j, x i ≠ x j) {A : Format I}
    {B C : Type} [Fintype B] [DecidableEq B] [DecidableEq C]
    (bits : B → Type) [∀ i,Fintype (bits i)] [∀ i,DecidableEq (bits i)]
    (gate : Word.Inputs bits → Finset C) (d : Finset C)
    (register : (i : B) → Labels A → Finset (bits i)) :
    let φ := (fixedPoint P x varies).signal
    let f := fun z => Word.mask d (gate z)
    (∀ z, f z = ∑ a ∈ Word.gateSupport bits f, ∏ i,Word.mask (Word.slice bits a i) (z i)) ∧
    φ.value A (fun t => f (fun i => register i t)) ≤
      ∑ a ∈ Word.gateSupport bits f, ∏ i,φ.value A (fun t => Word.mask (Word.slice bits a i) (register i t)) :=
  ⟨Word.substitution bits (fun z => Word.mask d (gate z)),
   Word.gate_price bits (fixedPoint P x varies).signal (fun z => Word.mask d (gate z)) register⟩

theorem original_G5 (x : I → H) {A : Format I} {n : ℕ} (N : Network A n) :
    height P x A N.result ≤
      ↑(∑ i, P.width.value ((N.sites i).image x) * EuclideanCuts.logDim (Fintype.card (N.signal i).ix)) := by
  by_cases nz : N.result = 0
  · simp [height, nz]
  rw [height, if_neg nz, WithBot.coe_le_coe]
  by_cases varies : ∃ i j, x i ≠ x j
  · have tests : Nonempty (Labels A) := by
      by_contra bad
      exact nz (funext fun z => (bad ⟨z⟩).elim)
    have possible (i : Fin n) : 0 < Fintype.card (N.signal i).ix :=
      Fintype.card_pos_iff.mpr ⟨N.execution (Classical.choice tests) i⟩
    have positive : 0 < (signalCopies P x varies).value A N.result :=
      zero_lt_one.trans_le ((fixedPoint P x varies).one_le A N.result nz)
    rw [fixed_evaluates P x varies A N.result nz]
    exact network_log_price (signalCopies P x varies) N possible positive
  · let a := x (Classical.arbitrary I)
    have same : x = fun _ => a := funext fun i => Classical.not_not.mp (fun ne => varies ⟨i,_,ne⟩)
    rw [same, P.collapsed]
    have disappear (i : Fin n) : P.width.value ((N.sites i).image (fun _ => a)) = 0 := by
      rw [Finset.image_const ⟨N.owner i,N.origin i⟩, singleton_width P]
    simp [disappear]

open ExternalPrice.FiniteAlphabets

theorem original_G5_finite_alphabets (x : I → H) {n : ℕ}
    (X : I → Type*) [∀ s, Fintype (X s)] (A : Fin n → Type*) [∀ i, Fintype (A i)]
    (owner : Fin n → I) (sites : Fin n → Finset I) (origin : ∀ i, owner i ∈ sites i)
    (gate : (i : Fin n) → X (owner i) →
      ((j : Fin n) → j < i → owner i ∈ sites j → A j) → A i)
    (out : (s : I) → X s → ((i : Fin n) → s ∈ sites i → A i) → F₂) :
    height P x (fun s => axis (X s)) (table X A owner sites origin gate out ∘ (inputs X).symm) ≤
      ↑(∑ i, P.width.value ((sites i).image x) * EuclideanCuts.logDim (Fintype.card (A i))) := by
  have bound := original_G5 P x (network X A owner sites origin gate out)
  rw [original_table X A owner sites origin gate out] at bound
  simpa only [signal_card] using bound

theorem original_G5_output_mask (x : I → H) {n : ℕ}
    (X : I → Type*) [∀ s, Fintype (X s)] (A : Fin n → Type*) [∀ i, Fintype (A i)]
    (owner : Fin n → I) (sites : Fin n → Finset I) (origin : ∀ i, owner i ∈ sites i)
    (gate : (i : Fin n) → X (owner i) →
      ((j : Fin n) → j < i → owner i ∈ sites j → A j) → A i)
    (i : Fin n) {B : Type} [DecidableEq B] (word : A i → Finset B) (d : Finset B) :
    height P x (fun s => axis (X s)) ((fun z => Word.mask d (word (runSignal X A owner sites gate z i))) ∘
      (inputs X).symm) ≤
      ↑(∑ j, P.width.value ((sites j).image x) * EuclideanCuts.logDim (Fintype.card (A j))) := by
  have bound := original_G5_finite_alphabets P x X A owner sites origin gate
    (signalOutput X A owner sites origin i (fun v => Word.mask d (word v)))
  rwa [signal_table] at bound

#print axioms signalCopies
#print axioms original_eight
#print axioms original_nine
#print axioms original_G5
#print axioms original_G5_finite_alphabets
#print axioms original_G5_output_mask

end Paper7.CitedEuclidean
