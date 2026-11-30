import FixedTrivialRows
import Paper7.NativeDfsFileForward

noncomputable section
namespace SharpETH.Ordinary
open Paper7 NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages FiniteControl
open SharpUpper.Canonical (Rows source)

def easyRows (r : Rows) : Bool := r.isEmpty || hasEmpty r

theorem computes_trivial_tag :
    Computes (fun i : ℕ × Rows => source i.1 i.2)
      (fun i=>easyRows i.2 :: source i.1 i.2) := by
  let src := fun i : ℕ × Rows => source i.1 i.2
  have f : Computes src (fun i=>[easyRows i.2]) := by
    apply (SharpUpper.Canonical.Loop.Computes.selectEmpty
      SharpUpper.Canonical.Physical.CPCursor.prints_row_count.computes
      (constant src [true]).computes computes_has_empty).congr
    intro i
    cases i.2 <;> simp [easyRows,SharpUpper.Canonical.tally]
  exact f.append (copy src).computes

/-- Prefix computation with actual charged FileCall, preserving arbitrary
downstream (including superpolynomial) time and maximum visited radius. -/
theorem measured_forward {α : Type} {src inp : α→Files.Word}
    (first : Computes src inp) (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A e : ℕ, ∀ i y t W,
      FileCall.Returns D d (Fields.word (inp i)) y t W →
      let P := A*((src i).length+1)^e
      ∃ u ≤ P+1+t, FileCall.Returns Z o (Fields.word (src i)) y u (max P W) := by
  obtain ⟨P,p,A,a,run⟩ := first
  refine ⟨call P p D,Preparation.slot p d,A,a,?_⟩
  intro i y t W next
  obtain ⟨u,hu,before⟩ := run i
  obtain ⟨v,hv,whole⟩ := FileCall.executed P p D d _ _ _ u t _ W before next
  exact ⟨v, by omega, whole⟩

#print axioms computes_trivial_tag
#print axioms measured_forward
end SharpETH.Ordinary
