import SharpFixedCodeRoundtrip

noncomputable section
namespace SharpETH.Fixed.Trivial

open scoped Classical
open SharpUpper.Canonical CodeNormalization

theorem has_empty_iff {n : ℕ} {rows : Rows} {F : Formula (Fin n)}
    (rel : entireCodeRelation n rows F) :
    rows.any (·.isEmpty) = true ↔ (∅ : Clause (Fin n)) ∈ F := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨r,hr,hm⟩
    have e : r=[] := List.isEmpty_iff.mp hm
    obtain ⟨C,mem,code⟩ := rel.1 r hr
    have C0 : C=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro l hl
      have x := (code (encodePair l)).mpr ⟨l,hl,rfl⟩
      simp [e] at x
    exact C0 ▸ mem
  · intro h
    obtain ⟨r,mem,code⟩ := rel.2 ∅ h
    have r0 : r=[] := by
      cases r with
      | nil => rfl
      | cons c l =>
        obtain ⟨p,hp,_⟩ := (code c).mp (by simp)
        simp at hp
    exact ⟨r,mem,List.isEmpty_iff.mpr r0⟩

theorem source_count_with_empty {n : ℕ} {F : Formula (Fin n)}
    (h : (∅ : Clause (Fin n)) ∈ F) : sourceCount F = 0 := by
  have e : IsEmpty {a : Fin n→Bool // sourceOK F a} := by
    refine ⟨fun a=>?_⟩
    obtain ⟨l,mem,_⟩ := a.property ⟨∅,h⟩
    exact Finset.notMem_empty l mem
  letI := e
  simp [sourceCount]

theorem source_count_empty_formula (n : ℕ) : sourceCount (∅ : Formula (Fin n)) = 2^n := by
  let E : {a : Fin n→Bool // sourceOK ∅ a} ≃ (Fin n→Bool) :=
    ⟨Subtype.val,fun a=>⟨a,fun C=>False.elim (Finset.notMem_empty C.val C.property)⟩,
       fun a=>by cases a;rfl,fun _=>rfl⟩
  simpa only [sourceCount,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using Fintype.card_congr E

theorem trivial_word_correct {n : ℕ} {rows : Rows} {F : Formula (Fin n)}
    (rel : entireCodeRelation n rows F)
    (degenerate : rows=[] ∨ rows.any (·.isEmpty)=true) :
    (if rows.any (·.isEmpty) then 0 else 2^n) = sourceCount F := by
  rcases degenerate with hn | he
  · have f : F=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro C h
      obtain ⟨r,hr,_⟩ := rel.2 C h
      simp [hn] at hr
    simp [hn,f,source_count_empty_formula]
  · rw [if_pos he,source_count_with_empty ((has_empty_iff rel).mp he)]

#print axioms has_empty_iff
#print axioms source_count_with_empty
#print axioms source_count_empty_formula
#print axioms trivial_word_correct
end SharpETH.Fixed.Trivial
