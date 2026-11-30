import Paper7.CircuitOraclePositions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-! For a fixed advice string and fixed first-positive positions, the
simulated trajectory identifies specific addresses. Distinct compatible
positive addresses belong to different rows, forcing that many key values. -/

namespace Paper7.CircuitLanguages.Hidden
open scoped BigOperators
abbrev Flags (N : ℕ) := Fin N→Bool
abbrev Keys (N A : ℕ) := Fin N→Fin A
abbrev Cell (N A : ℕ) := Fin N×Fin A
abbrev World (N A : ℕ) := Flags N×Keys N A

def mark (u : World N A) (c : Cell N A) := u.1 c.1 && (u.2 c.1==c.2)

namespace Routine
variable {S O : Type} (R : Routine (Cell N A) S O)

def Permits (s : S) (P : Finset ℕ) (z : Keys N A) := ∀i∈P,∃c,
  R.site s (fun t _ => guess P t) i=some c ∧ z c.1=c.2

noncomputable def keyPool (s : S) (P : Finset ℕ) : Finset (Keys N A) := by
  classical exact Finset.univ.filter (R.Permits s P)

theorem pool_mem (s : S) (P : Finset ℕ) (z : Keys N A) : z∈R.keyPool s P ↔ R.Permits s P z := by
  classical simp [keyPool]

theorem key_bound (s : S) (P : Finset ℕ) : (R.keyPool s P).card≤A^(N-P.card) := by
  classical
  by_cases inhabited : (R.keyPool s P).Nonempty
  · obtain ⟨z₀,h₀⟩ := inhabited
    have v (i : ↥P) := (R.pool_mem s P z₀).mp h₀ i.val i.property
    choose address found valid using v
    let row (i : ↥P) := (address i).1
    have distinct : Function.Injective row := by
      intro i j eq
      have cell : address i=address j := Prod.ext eq ((valid i).symm.trans ((congrArg z₀ eq).trans (valid j)))
      by_contra diff
      have ij : i.val≠j.val := fun h => diff (Subtype.ext h)
      rcases lt_or_gt_of_ne ij with lo|hi
      · exact R.fresh_unique s _ lo (address j) ((found i).trans (congrArg some cell)) (found j)
      · exact R.fresh_unique s _ hi (address i) ((found j).trans (congrArg some cell.symm)) (found i)
    let U := Finset.univ.image row
    have count : U.card=P.card := by simp [U,Finset.card_image_of_injective _ distinct]
    have determined (z : Keys N A) (hz : z∈R.keyPool s P) (r : Fin N) (hr : r∈U) : z r=z₀ r := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨c,hc,good⟩ := (R.pool_mem s P z).mp hz i.val i.property
      have same := Option.some.inj ((found i).symm.trans hc)
      subst c
      exact good.trans (valid i).symm
    let outside (z : ↥(R.keyPool s P)) (i : ↥Uᶜ) := z.val i.val
    have faithful : Function.Injective outside := by
      intro z w eq
      apply Subtype.ext
      funext i
      by_cases h : i∈U
      · exact (determined z.val z.property i h).trans (determined w.val w.property i h).symm
      · exact congrFun eq ⟨i,Finset.mem_compl.mpr h⟩
    have size := Fintype.card_le_of_injective outside faithful
    simpa [Finset.card_compl,count] using size
  · rw [Finset.not_nonempty_iff_eq_empty.mp inhabited]
    simp

theorem high_keys (s : S) (u : World N A) (Q j : ℕ) (many : j≤(R.positives s (mark u) Q).card) :
    ∃P∈(Finset.range Q).powersetCard j,u.2∈R.keyPool s P := by
  obtain ⟨P,hP,trace⟩ := R.high_transcript s (mark u) Q j many
  refine ⟨P,hP,(R.pool_mem s P u.2).mpr (fun i mem => ?_)⟩
  obtain ⟨c,hit,positive⟩ := trace i mem
  simp [mark] at positive
  exact ⟨c,hit,positive.2⟩

end Routine
end Paper7.CircuitLanguages.Hidden
#print axioms Paper7.CircuitLanguages.Hidden.Routine.key_bound
