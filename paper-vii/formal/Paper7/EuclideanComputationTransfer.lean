import Paper7.EuclideanLowerBounds
import Paper7.AlgebraBinaryHomogenize
import Paper7.ExternalBinaryTransport

/-! Transfer the uniform price inequality to the actual size of a symbolic
binary program. A terminalwise physical restriction can certify its price.
A linear map on the whole coefficient space can send one basis array to an
arbitrary target. -/

noncomputable section

namespace Paper7.BalancedFactors.CitedTransfer

open Finset EuclideanCuts EuclideanGaussian CitedEuclidean
open scoped BigOperators Classical

variable {V E K : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E] [Field K]

private theorem some_cut (V : Type) [Fintype V] [DecidableEq V] (hd : 2 ≤ Fintype.card V) :
    Nonempty (eligible V (Fintype.card V)) := by
  let d := Fintype.card V
  obtain ⟨U,_,size⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := (d+1)/2)
    (by rw [card_univ]; change (d+1)/2 ≤ d; omega)
  exact ⟨⟨U,mem_filter.mpr ⟨mem_univ _,by change d < 3*U.card ∧ 3*U.card ≤ 2*d; rw [size]; change 2 ≤ d at hd; omega⟩⟩⟩

theorem uniform (P : Placed K (Space E)) (p : E → Bool → V) (q : E → ℕ) (hq : ∀ e, 1 ≤ q e)
    (width : 0 < ∑ e, logDim (q e)) (hd : 2 ≤ Fintype.card V) (g : ℕ)
    (T : Exponents (SlotVar p q) (Fintype.card V) → K) (ε B : ℝ) (nz : T ∘ slotIndex p q ≠ 0)
    (high : 2 * (∑ e, logDim (q e)) - ε ≤ logPrice P q (T ∘ slotIndex p q))
    (cuts : ∀ U ∈ eligible V (Fintype.card V), B ≤ magnitude p (color U) (fun e => logDim (q e)))
    (border : Border (binaryOutputs (SlotVar p q) K (Fintype.card V) g) T) :
    B - Real.sqrt ((∑ e, logDim (q e)) * (ε + premium E * Fintype.card V)) ≤ logDim (3*g+1) := by
  let A := eligible V (Fintype.card V)
  let : Nonempty A := some_cut V hd
  have he := original_G1_uniform P p q hq width (fun U : A => color U.val) (fun _ => 3*g+1)
    (fun _ => Nat.succ_pos (3*g)) (T ∘ slotIndex p q) nz ε B (3*g+1) (fun U => cuts U.val U.property)
    (fun _ => le_rfl) high (circuit_border p q hq hd _ _ (binary_border _ _ _ _ border))
  have count : Fintype.card A ≤ 2^(Fintype.card V) := by
    rw [Fintype.card_coe]
    exact (card_le_univ A).trans_eq Fintype.card_finset
  have realcount : (Fintype.card A : ℝ) ≤ (2:ℝ)^(Fintype.card V) := by exact_mod_cast count
  have log : Real.logb 2 (Fintype.card A) ≤ Fintype.card V := by
    have eq := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (Nat.cast_pos.mpr Fintype.card_pos) realcount
    simpa [Real.logb_pow] using eq
  exact (sub_le_sub_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left log (premium_pos E).le)) width.le)) B).trans he

/-- The source budget may be any function of the original computation
size. Only the number of gates in the constructed formal circuit is used. -/
theorem computation (P : Placed K (Space E)) (p : E → Bool → V) (q : E → ℕ) (hq : ∀ e, 1 ≤ q e)
    (width : 0 < ∑ e, logDim (q e)) (hd : 2 ≤ Fintype.card V) (s g : ℕ) (budget : ℕ → ℕ)
    (cost : g ≤ budget (s+1)) (T : Exponents (SlotVar p q) (Fintype.card V) → K) (ε B : ℝ)
    (nz : T ∘ slotIndex p q ≠ 0) (high : 2 * (∑ e, logDim (q e)) - ε ≤ logPrice P q (T ∘ slotIndex p q))
    (cuts : ∀ U ∈ eligible V (Fintype.card V), B ≤ magnitude p (color U) (fun e => logDim (q e)))
    (border : Border (binaryOutputs (SlotVar p q) K (Fintype.card V) g) T) :
    B - Real.sqrt ((∑ e, logDim (q e)) * (ε + premium E * Fintype.card V)) ≤
      logDim (3*(budget (s+1)+1)*(Fintype.card V+1)^2) := by
  apply (uniform P p q hq width hd g T ε B nz high cuts border).trans
  apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
  exact_mod_cast (show 3*g+1 ≤ 3*(budget (s+1)+1)*(Fintype.card V+1)^2 from
    (show 3*g+1 ≤ 3*(budget (s+1)+1) by omega).trans (Nat.le_mul_of_pos_right _ (by positivity)))

section Substitution

open MvPolynomial SharedCircuit

variable {G H : Type} (s : G → Poly H K) (hs : ∀ g, (s g).totalDegree ≤ 1)

/-- An arbitrary affine polynomial substitution preserves the free-leaf
condition. No coordinate factorization by physical terminal is imposed. -/
def substitutedLeaf (a : AffineLeaf G K) : AffineLeaf H K := by
  refine ⟨eval₂Hom C s a.val,?_⟩
  conv_lhs => rw [a.val.as_sum, map_sum]
  exact totalDegree_finsetSum_le fun m hm =>
    ((affine_monomial s hs m (a.val.coeff m)).trans (le_totalDegree hm)).trans a.property

include hs in
/-- Apply the original table substitution before extracting any coefficient.
The resulting program has the identical number of binary operations. -/
theorem before_extraction {n : ℕ} (P : Program (Node (AffineLeaf G K)) n) (o : Ref (AffineLeaf G K) n)
    (k : ℕ) : coefficients k (eval₂Hom C s (o.value Subtype.val (P.run (Node.value Subtype.val)))) ∈
      binaryOutputs H K k n := by
  let f := substitutedLeaf s hs
  refine ⟨n,le_rfl,LeafTransport.program f P,LeafTransport.ref f o,?_⟩
  exact congrArg (coefficients k)
    (LeafTransport.output (eval₂Hom C s) f Subtype.val Subtype.val (fun _ => rfl) P o).symm

end Substitution

theorem independent_log (P : Placed K (Space E)) (q : E → ℕ) (hq : ∀ e, 1 ≤ q e) :
    logPrice P q (wireTensor (K := K) q) = 2 * ∑ e,logDim (q e) :=
  independent_terminal_price P q hq

theorem terminal_restriction (P : Placed K (Space E)) (q : E → ℕ) (hq : ∀ e, 1 ≤ q e) (T : Tensor q K)
    (M : (i : Ends E) → (terminalAxes q i).ix → (terminalAxes q i).ix → K)
    (localMaps : localImage M (pack q T) = pack q (wireTensor (K := K) q)) :
    2 * (∑ e, logDim (q e)) ≤ logPrice P q T := by
  letI : Nonempty (Fin (Fintype.card E)) := Nonempty.map (Fintype.equivFin E) inferInstance
  rw [← independent_log P q hq]
  change P.price (terminal E) _ (pack q (wireTensor q)) ≤ _
  rw [← localMaps]
  exact P.monotone (terminal E) M (pack q T)

theorem global_linear {A B : Type*} [DecidableEq A] (i : A) (T : B → K) :
    ∃ L : (A → K) →ₗ[K] (B → K), L (Pi.single i 1) = T := by
  refine ⟨(LinearMap.proj i : (A → K) →ₗ[K] K).smulRight T,?_⟩
  simp

#print axioms uniform
#print axioms computation
#print axioms before_extraction
#print axioms independent_log
#print axioms terminal_restriction
#print axioms global_linear

end Paper7.BalancedFactors.CitedTransfer
