import NativeModeDigits

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.ModeTraversal
open scoped BigOperators Classical

noncomputable instance packedWordFintype (I : Type) [Fintype I] [DecidableEq I] (K : Nat) : Fintype (Word I K) := by
  unfold Word
  infer_instance

variable {U I R : Type} [Fintype U] [Fintype I] [DecidableEq I]
  [AddCommMonoid R]

def eligible (K : Nat) : Finset (Finset U) :=
  (Finset.univ : Finset U).powerset.filter (fun S=>S.card≤K)

theorem eligible_iff (K : Nat) (S : Finset U) :
    S∈(eligible K : Finset (Finset U)) ↔ S.card≤K := by
  simp [eligible]

def codeOf (owner : U→I) (K : Nat) (S : Finset U) : Word I K :=
  if h : S.card≤K then
    ((legalModes (modeOf owner Finset.univ) K)
      ⟨modeOf owner S,(mode_budget_iff owner S K).mpr h⟩).val
  else fun _ _=>false

theorem codeOf_valid (owner : U→I) (K : Nat) (S : Finset U) (h : S.card≤K) :
    legal (modeOf owner Finset.univ) K (readMode (codeOf owner K S)) := by
  unfold codeOf
  rw [dif_pos h]
  exact (((legalModes (modeOf owner Finset.univ) K)
      ⟨modeOf owner S,(mode_budget_iff owner S K).mpr h⟩)).property

theorem no_illegal_fibre (owner : U→I) (K : Nat) (w : Word I K)
    (h : ¬legal (modeOf owner Finset.univ) K (readMode w)) :
    (eligible K : Finset (Finset U)).filter (fun S=>codeOf owner K S=w)=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro S e
  obtain ⟨le,id⟩ := Finset.mem_filter.mp e
  apply h
  rw [←id]
  exact codeOf_valid owner K S ((eligible_iff K S).mp le)

/-- Exact support-sum partition over all binary visits, including invalid
encodings. The proof is a bijective accounting identity. It does not
materialize the exponential support family in the ordinary machine. -/
theorem sum_over_packed_modes (owner : U→I) (K : Nat) (f : Finset U→R) :
    (∑ w : Word I K, ∑ S ∈ (eligible K : Finset (Finset U)).filter
      (fun T=>codeOf owner K T=w), f S) = ∑ S ∈ eligible K, f S := by
  classical
  exact Finset.sum_fiberwise (eligible K) (codeOf owner K) f

#print axioms codeOf_valid
#print axioms no_illegal_fibre
#print axioms sum_over_packed_modes
end SharpETH.Compact.ModeTraversal




set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.ModeTraversal
open scoped BigOperators Classical

variable {U I R : Type} [Fintype U] [Fintype I] [DecidableEq I]

theorem read_source_code (owner : U → I) (K : Nat) (S : Finset U) (h : S.card ≤ K) :
    readMode (codeOf owner K S) = modeOf owner S := by
  unfold codeOf
  rw [dif_pos h]
  exact congrArg Subtype.val ((legalModes (modeOf owner Finset.univ) K).symm_apply_apply
    ⟨modeOf owner S, (mode_budget_iff owner S K).mpr h⟩)

theorem legal_code_fibre (owner : U → I) (K : Nat) (w : Word I K)
    (hw : legal (modeOf owner Finset.univ) K (readMode w)) (S : Finset U) :
    (S ∈ (eligible K : Finset (Finset U)) ∧ codeOf owner K S = w) ↔
      modeOf owner S = readMode w := by
  constructor
  · rintro ⟨h, eq⟩
    exact (read_source_code owner K S ((eligible_iff K S).mp h)).symm.trans (congrArg readMode eq)
  · intro eq
    have h : S.card ≤ K := (mode_budget_iff owner S K).mp (eq.symm ▸ hw)
    refine ⟨(eligible_iff K S).mpr h, ?_⟩
    let A : {v : Word I K // legal (modeOf owner Finset.univ) K (readMode v)} :=
      ⟨codeOf owner K S, codeOf_valid owner K S h⟩
    let B : {v : Word I K // legal (modeOf owner Finset.univ) K (readMode v)} := ⟨w, hw⟩
    have same : (legalModes (modeOf owner Finset.univ) K).symm A =
        (legalModes (modeOf owner Finset.univ) K).symm B :=
      Subtype.ext ((read_source_code owner K S h).trans eq)
    exact congrArg Subtype.val ((legalModes (modeOf owner Finset.univ) K).symm.injective same)

/-- Exact packed indices select the corresponding degree fibre. No extra
cardinality filter is needed in the fibre of an already accepted word. -/
theorem packed_legal_fibre_exact (owner : U → I) (K : Nat) (w : Word I K)
    (hw : legal (modeOf owner Finset.univ) K (readMode w)) [AddCommMonoid R]
    (F : Finset U → R) :
    ∑ S ∈ (eligible K : Finset (Finset U)).filter (fun T => codeOf owner K T = w), F S =
      ∑ S ∈ (Finset.univ : Finset (Finset U)).filter (fun S => modeOf owner S = readMode w), F S := by
  classical
  congr 1
  ext S
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
    legal_code_fibre owner K w hw S

#print axioms read_source_code
#print axioms legal_code_fibre
#print axioms packed_legal_fibre_exact
end SharpETH.Compact.ModeTraversal



set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.ModeTraversal
open scoped BigOperators Classical

/-- The actual rectangular loop adds zero on rejected words. On accepted
words it consumes the contraction on the exact decoded fibre. -/
theorem sum_actual_packed_contractions {U I R : Type} [Fintype U] [Fintype I]
    [DecidableEq I] [AddCommMonoid R]
    (owner : U → I) (K : Nat) (F : Finset U → R) (J : Word I K → R)
    (ok : ∀ w : Word I K, legal (modeOf owner Finset.univ) K (readMode w) →
      J w =
        ∑ S ∈ (Finset.univ : Finset (Finset U)).filter (fun S => modeOf owner S = readMode w), F S)
    (no : ∀ w : Word I K, ¬ legal (modeOf owner Finset.univ) K (readMode w) → J w = 0) :
    (∑ w : Word I K,J w) = ∑ S ∈ eligible K, F S := by
  classical
  rw [← sum_over_packed_modes owner K F]
  refine Finset.sum_congr rfl ?_
  intro w _
  by_cases h : legal (modeOf owner Finset.univ) K (readMode w)
  · rw [ok w h, packed_legal_fibre_exact owner K w h F]
  · rw [no w h, no_illegal_fibre owner K w h, Finset.sum_empty]

#print axioms sum_actual_packed_contractions
end SharpETH.Compact.ModeTraversal
