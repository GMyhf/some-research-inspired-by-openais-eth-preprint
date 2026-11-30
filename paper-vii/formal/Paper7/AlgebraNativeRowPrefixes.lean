import Paper7.AlgebraNativeFiniteRow

/-! Every printed prefix of the scaled row has its true nominal
residue, even when the individual unscaled summands have poles. -/

namespace Paper7.NativeRow

open TruncatedProbeMenu NativeCauchy NativeFinite
open scoped BigOperators

variable {a u M : ℕ}

noncomputable def minimallyScaled (i : Index a u M) : Base :=
  Classical.choose (pole_clears (coefficient M i.1 i.2))

theorem minimallyScaled_spec (i : Index a u M) :
    rationalMap (minimallyScaled i)=(2 : ℚ)^(pole (coefficient M i.1 i.2))*coefficient M i.1 i.2 :=
  Classical.choose_spec (pole_clears (coefficient M i.1 i.2))

theorem scaled_factor (i : Index a u M) :
    scaled i=(2 : Base)^(budget a u M-pole (coefficient M i.1 i.2))*minimallyScaled i := by
  apply rationalMap_injective
  rw [scaled_spec,map_mul,map_pow,map_ofNat,minimallyScaled_spec,←mul_assoc,←pow_add,
    Nat.sub_add_cancel (pole_budget i)]

variable {A : Type} [CommRing A]

theorem scaled_congruence (κ : Base→+*A) (i : Index a u M) {p q : ℕ}
    (qbound : p+pole (coefficient M i.1 i.2) ≤ q) (x y : A)
    (same : NativeWords.reduce A q x=NativeWords.reduce A q y) :
    NativeWords.reduce A (budget a u M+p) (κ (scaled i)*x)=
      NativeWords.reduce A (budget a u M+p) (κ (scaled i)*y) := by
  apply (NativeWords.same_iff A _ _ _).mpr
  rw [←mul_sub]
  have lower : (2 : A)^(budget a u M-pole (coefficient M i.1 i.2))∣κ (scaled i) := by
    rw [scaled_factor,map_mul,map_pow,map_ofNat]
    exact dvd_mul_right _ _
  have hd := mul_dvd_mul lower ((NativeWords.same_iff A q x y).mp same)
  rw [←pow_add] at hd
  apply (pow_dvd_pow (2 : A) (show budget a u M+p ≤ budget a u M-pole (coefficient M i.1 i.2)+q from by
    have h := pole_budget i
    omega)).trans hd

theorem term_projection (κ : Base→+*A) {p w : ℕ} (pw : p ≤ w)
    (W q : Index a u M→ℕ) (hw : ∀i,budget a u M+w ≤ W i)
    (hq : ∀i,q i ≤ W i) (qbound : ∀i,p+pole (coefficient M i.1 i.2) ≤ q i)
    (x : (i : Index a u M)→NativeWords.Word A (W i)) (reference : Index a u M→A)
    (same : ∀i,down (hq i) (x i)=NativeWords.reduce A (q i) (reference i))
    (i : Index a u M) :
    down (Nat.add_le_add_left pw (budget a u M)) (term κ w W hw x i)=
      NativeWords.reduce A (budget a u M+p) (κ (scaled i)*reference i) := by
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (x i)
  have hsame := same i
  rw [←hz,down_reduce] at hsame
  rw [term,←hz,down_reduce,←map_mul,down_reduce]
  exact scaled_congruence κ i (qbound i) z (reference i) hsame

noncomputable def rowPrefix (κ : Base→+*A) (w : ℕ) (W : Index a u M→ℕ)
    (hw : ∀i,budget a u M+w ≤ W i) (x : (i : Index a u M)→NativeWords.Word A (W i))
    (order : List (Index a u M)) := (order.map (term κ w W hw x)).sum

theorem prefix_projection (κ : Base→+*A) {p w : ℕ} (pw : p ≤ w)
    (W q : Index a u M→ℕ) (hw : ∀i,budget a u M+w ≤ W i)
    (hq : ∀i,q i ≤ W i) (qbound : ∀i,p+pole (coefficient M i.1 i.2) ≤ q i)
    (x : (i : Index a u M)→NativeWords.Word A (W i)) (reference : Index a u M→A)
    (same : ∀i,down (hq i) (x i)=NativeWords.reduce A (q i) (reference i))
    (order : List (Index a u M)) (k : ℕ) :
    down (Nat.add_le_add_left pw (budget a u M)) (rowPrefix κ w W hw x (order.take k))=
      NativeWords.reduce A (budget a u M+p)
        (((order.take k).map (fun i=>κ (scaled i)*reference i)).sum) := by
  simp only [rowPrefix,map_list_sum,List.map_map,Function.comp_def,
    term_projection κ pw W q hw hq qbound x reference same]

#print axioms scaled_congruence
#print axioms prefix_projection

end Paper7.NativeRow
