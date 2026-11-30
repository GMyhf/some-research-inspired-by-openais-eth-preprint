import Paper7.NativeChosenRowAction
import Paper7.NativeOriginalSourceFactors
import Paper7.AlgebraPermissionExposedCountShift

/-! The actual code frequencies are exactly the original dependent
row-choice exponent. Zero-filled absent targets detect illegal labels. -/
namespace Paper7.NativeChoiceFrequency
open NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
open scoped BigOperators

noncomputable def count {M:ℕ} (codes:Fin M→ℕ) (c:ℕ):ℕ:=∑i,if codes i=c then 1 else 0

theorem count_positive {M:ℕ} (codes:Fin M→ℕ) (c:ℕ) (i:Fin M) (hit:codes i=c):0<count codes c:=by
  classical
  have one:(if codes i=c then 1 else 0:ℕ)≤∑j:Fin M,if codes j=c then 1 else 0:=
    Finset.single_le_sum (f:=fun j:Fin M=>if codes j=c then 1 else 0)
      (fun j _=>Nat.zero_le _) (Finset.mem_univ i)
  rw [if_pos hit] at one
  exact one

theorem degree_at {M B groups d K:ℕ} {s:Symbols B groups} {p:Fin B} {g:Fin groups}
    (pick:Fin M→Option (Target s p g d K)) (u:Target s p g d K):
    ModeChoices.degreeOf pick u=count (NativeChosenRow.choiceCode∘pick) (NativeChosenRow.choiceCode (some u)):=by
  classical
  rw [ModeChoices.degreeOf,Finsupp.finset_sum_apply,count]
  apply Finset.sum_congr rfl
  intro i _
  cases h:pick i with
  | none=>simp only [ModeChoices.exponent,Finsupp.zero_apply,Function.comp_apply,h,
      NativeChosenRow.choiceCode,NativePublicChoice.code]
          rw [if_neg (by omega : ¬(0=1+u.1.val.val*K+u.2.val))]
  | some v=>
    have eq:(NativeChosenRow.choiceCode (some v)=NativeChosenRow.choiceCode (some u))↔v=u:=by
      constructor
      · intro same;exact Option.some.inj (NativeChosenRow.code_injective same)
      · rintro rfl;rfl
    simp only [ModeChoices.exponent,Finsupp.single_apply,Function.comp_apply,h,eq]

theorem absent {M B groups d K:ℕ} {s:Symbols B groups} {p:Fin B} {g:Fin groups}
    (pick:Fin M→Option (Target s p g d K)) (r:Tile d) (k:Fin K) (off:¬Crossing s p g r):
    count (NativeChosenRow.choiceCode∘pick) (NativePublicChoice.code K r.val k.val)=0:=by
  classical
  apply Finset.sum_eq_zero
  intro i _
  apply if_neg
  intro eq
  cases h:pick i with
  | none=>simp only [Function.comp_apply,h,NativeChosenRow.choiceCode,NativePublicChoice.code] at eq;omega
  | some u=>
    simp only [Function.comp_apply,h,NativeChosenRow.choiceCode] at eq
    have tiles:=NativePublicChoice.injective K u.1.val.val r.val u.2.val k.val u.2.isLt k.isLt eq
    have same:u.1.val=r:=Fin.ext tiles.1
    exact off (same ▸ u.1.property)

theorem degree_iff {M B groups d K:ℕ} {s:Symbols B groups}
    (β:Address s d K) (p:Fin B) (g:Fin groups) (pick:Fin M→Option (Target s p g d K)):
    ModeChoices.degreeOf pick=β p g ↔ ∀(r:Tile d) (k:Fin K),
      count (NativeChosenRow.choiceCode∘pick) (NativePublicChoice.code K r.val k.val)=
        NativeOriginalSourceFactors.dense β p g r k:=by
  classical
  constructor
  · intro same r k
    by_cases cross:Crossing s p g r
    · have at_:=congrArg (fun b:Target s p g d K→₀ℕ=>b (⟨r,cross⟩,k)) same
      dsimp only at at_
      rw [degree_at] at at_
      exact at_.trans (by simp only [NativeOriginalSourceFactors.dense,dif_pos cross])
    · rw [absent pick r k cross]
      simp only [NativeOriginalSourceFactors.dense,dif_neg cross]
  · intro counts
    ext u
    rw [degree_at]
    exact (counts u.1.val u.2).trans (by simp only [NativeOriginalSourceFactors.dense,dif_pos u.1.property])

#print axioms count_positive
#print axioms degree_at
#print axioms absent
#print axioms degree_iff
end Paper7.NativeChoiceFrequency
