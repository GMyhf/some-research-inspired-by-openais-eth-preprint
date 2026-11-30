import Paper7.AlgebraPermissionUpdateTrace

/-! Weight the actual updates, indexed by padded time and physical source
coordinate. The address is free to vary within a protocol leaf. -/

namespace Paper7.PermissionUpdatePrice

open Finset CopyCuts PermissionUpdateTrace PermissionProtocolLeaves WordRestriction SwitchRank AnalysisSplit
open scoped BigOperators Classical

variable {N K k u : ℕ} {Q A : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
  {C : Q → Port N K → Bool} (run : (Port N K → Bool) → List (Q×ℚ))
  (P : (i : Fin (longest run)) → (q : Q) → Local C q) (m : Q → ℕ)

noncomputable def total := ∑ iq : Fin (longest run) × Q,
    ((2:ℚ)^(P iq.1 iq.2).tree.depth * (P iq.1 iq.2).width) * (1/(2:ℚ)^m iq.2)

omit [DecidableEq Q] [Nonempty Q] in
theorem charged :
    PermissionMixedPrice.total (fun iq : Fin (longest run) × Q => item (P iq.1 iq.2)) m ≤ total run P m := by
  apply sum_le_sum
  intro iq _
  change (↑(item (P iq.1 iq.2)).capacity : ℚ) * (1/(2:ℚ)^m iq.2) ≤ _
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast cost (P iq.1 iq.2)

variable [DecidableEq A] (src : Source N k K u A) (δ : Fin k→Bool) (width : ∀ q, m q ≤ k)
  (good : ∀ q, (m q : ℚ) ≤ |BangCore.dot (vec (SixFactors.owner src C false) (SixFactors.owner src C true) q)
    (BangCore.bitSign ∘ δ)|) (root : Fin N) (large : 2 ≤ N) (out : (Port N K→Bool)→ℤ)

include width good large in
omit [Nonempty Q] [DecidableEq A] in
theorem original (faithful : ∀ i q x, eval (P i q).tree (P i q).lhs (P i q).rhs
      (fun p => x p.val) (fun p => x p.val) = position (run x) i.val q)
    (recovery : ∀ x, ∃ e : ℤ, ((run x).map Prod.snd).sum = (out x : ℚ) + 2*e) :
    ((∀ x, (out x : ZMod 2) = (countCNF root x : ZMod 2)) → 1 ≤ total run P m) ∧
    ((∀ x, countCNF root x ≤ 1 → (out x : ZMod 2) = (countCNF root x : ZMod 2)) →
      (k.choose (k/2) : ℚ)/2^k ≤ total run P m) := by
  let B (iq : Fin (longest run)×Q) := item (P iq.1 iq.2)
  have congr (x) : ∃ e : ℤ, (∑ iq, (B iq).raw x) = (out x : ℚ) + 2*e := by
    rw [show (∑ iq, (B iq).raw x) = _ from assembled run P faithful x]
    exact recovery x
  have base := PermissionMixedPrice.cumulative B m src δ width good root large out congr
  exact ⟨fun h => (base.1 h).trans (charged run P m),fun h => (base.2 h).trans (charged run P m)⟩

omit [DecidableEq Q] [Nonempty Q] in
theorem maximum {b J e r : ℕ} (pos : 0 < r) (limits : ∀ i q, (P i q).tree.depth ≤ b ∧ (P i q).width ≤ J)
    (margins : ∀ q, e ≤ m q) (price : 1/(r:ℚ) ≤ total run P m) :
    e ≤ Nat.clog 2 (longest run) + b + Nat.clog 2 (Fintype.card Q*J) + Nat.clog 2 r := by
  have upper : total run P m ≤ ∑ _iq : Fin (longest run) × Q, ((2:ℚ)^b*J) * (1/(2:ℚ)^e) := by
    unfold total
    apply sum_le_sum
    intro iq _
    let a := P iq.1 iq.2
    have w : (a.width:ℚ) ≤ J := by exact_mod_cast (limits iq.1 iq.2).2
    have d : (2:ℚ)^a.tree.depth ≤ 2^b := pow_le_pow_right₀ (by decide) (limits iq.1 iq.2).1
    have h : (2:ℚ)^a.tree.depth * a.width ≤ 2^b*J :=
      mul_le_mul d w (Nat.cast_nonneg _) (by positivity)
    have frac : 1/(2:ℚ)^m iq.2 ≤ 1/(2:ℚ)^e :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by decide) (margins iq.2))
    exact mul_le_mul h frac (one_div_nonneg.mpr (pow_nonneg (by decide) _))
      (mul_nonneg (pow_nonneg (by decide) _) (Nat.cast_nonneg _))
  have h := price.trans upper
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul] at h
  have z : 1/(r:ℚ) ≤ ((longest run : ℚ) * 2^b * (Fintype.card Q*J)) / (2:ℚ)^e := by
    exact h.trans_eq (by ring)
  have pos' : (0:ℚ)<r := by exact_mod_cast pos
  have qbound := (div_le_div_iff₀ pos' (by positivity)).mp z
  rw [one_mul] at qbound
  have nbound : 2^e ≤ longest run * 2^b * (Fintype.card Q*J) * r := by exact_mod_cast qbound
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  simp only [pow_add]
  exact nbound.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _))
    (Nat.le_pow_clog (by decide) _)) (Nat.le_pow_clog (by decide) _))

#print axioms original
#print axioms maximum

end Paper7.PermissionUpdatePrice
