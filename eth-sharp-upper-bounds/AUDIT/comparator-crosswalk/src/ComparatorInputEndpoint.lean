import ComparatorInputBridge
import T2FullyNativeBoth

/-! Both density regimes on the exact comparator word, with no redundant canonicality
hypothesis and with the polynomial measured by the comparator's input bit length.
The machine and its clock are, explicitly, the ordinary 4.24 routine. -/
namespace SharpETH.Crosswalk.Input
open OAI.Algorithms.SubexponentialSAT
open SharpETH.Fixed.CanonicalDispatch Paper7.NativeDfsControl.Routines
noncomputable section

private theorem transfer (Z : Routine) {p B q : Nat}
    {n t A : Nat} (F : SAT.CNF (Fin n)) (v : ℝ)
    (bound : (t : ℝ) ≤ (A : ℝ) * (size (asInput F) : ℝ)^p * (2 : ℝ)^v)
    (hRun : Z.takes (src (asInput F)) (out (asInput F)) t (B*(size (asInput F))^q)) :
    (t : ℝ) ≤ (A : ℝ) * ((Encoding.formulaBitLength F : ℝ)+1)^p * (2 : ℝ)^v ∧
    Z.takes (Encoding.encodeCNF F) (SharpETH.Output.countWord (SAT.count F)) t
      (B*(Encoding.formulaBitLength F + 1)^q) := by
  have hL : size (asInput F) ≤ Encoding.formulaBitLength F + 1 := Nat.le_succ_of_le (size_le_input_length F)
  have hR : (size (asInput F) : ℝ) ≤ (Encoding.formulaBitLength F : ℝ) + 1 := by exact_mod_cast hL
  refine ⟨bound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hR p) (Nat.cast_nonneg _))
    (by positivity)),?_⟩
  rw [← word, ← count_word]
  exact Paper7.NativeDfsControl.Files.space_mono hRun (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hL q))

/-- One and the same file routine works for all official canonical encodings;
nothing here asserts that this routine already is an official PrimitiveMachine. -/
theorem sharp_on_comparator_words (k : Nat) (hk : 2 ≤ k) :
    ∃ Z : Routine,
      (∃ A p B q : Nat, ∃ R E : ℝ, 0 ≤ R ∧ 0 ≤ E ∧
        ∀ (n : Nat) (F : SAT.CNF (Fin n)), SAT.WidthAtMost k F →
          ∃ t : Nat, (t : ℝ) ≤ (A : ℝ)*((Encoding.formulaBitLength F : ℝ)+1)^p*
            (2 : ℝ)^(E+R*max 0 (generalScale n)) ∧
            Z.takes (Encoding.encodeCNF F) (SharpETH.Output.countWord (SAT.count F)) t
              (B*(Encoding.formulaBitLength F + 1)^q)) ∧
      (∀ δ : Nat, ∃ A p B q K : Nat,
        ∀ (n : Nat) (F : SAT.CNF (Fin n)), SAT.WidthAtMost k F → F.card ≤ δ*n →
          ∃ t : Nat, (t : ℝ) ≤ (A : ℝ)*((Encoding.formulaBitLength F : ℝ)+1)^p*
            (2 : ℝ)^(exponent k K (asInput F) (δ : ℝ)) ∧
            Z.takes (Encoding.encodeCNF F) (SharpETH.Output.countWord (SAT.count F)) t
              (B*(Encoding.formulaBitLength F + 1)^q)) := by
  obtain ⟨Z,gen,fix⟩ := SharpETH.Ordinary.t2_fully_native_both k hk
  refine ⟨Z,?_,?_⟩
  · obtain ⟨A,p,B,q,R,E,hR,hE,h⟩ := gen
    refine ⟨A,p,B,q,R,E,hR,hE,?_⟩
    intro n F hw
    obtain ⟨t,ht,hr⟩ := h (asInput F) (canonical F) ((width_iff F).2 hw)
    exact ⟨t,transfer Z F _ ht hr⟩
  · intro δ
    obtain ⟨A,p,B,q,K,h⟩ := fix δ
    refine ⟨A,p,B,q,K,?_⟩
    intro n F hw hm
    obtain ⟨t,ht,hr⟩ := h (asInput F) (canonical F) ((width_iff F).2 hw)
      (by rw [row_count]; exact hm)
    exact ⟨t,transfer Z F _ ht hr⟩

#print axioms sharp_on_comparator_words
end
end SharpETH.Crosswalk.Input

