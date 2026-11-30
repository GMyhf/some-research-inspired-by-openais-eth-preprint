import Paper7.NativeValueChoiceGrid
import Paper7.AlgebraPermissionCoordinateInput
import Paper7.WordClassPhysicalLists

/-! Read one full coefficient from the actual serialized return array.
This is an ordinary-machine slice, not a free indexed lookup. -/
noncomputable section
namespace Paper7.DiagonalClockAudit.HistogramSlice
open NativeDfsControl.Files NativeValueOracle WordClass.Physical NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open PermissionCoordinateInput

theorem read {A : Type} (src : A→NativeDfsControl.Files.Word) (w n i : A→Nat)
    (x : (a : A)→ℕ→FinitePrecision.Word (w a))
    (width : Num src w) (idx : Num src i) (hi : ∀a,i a<n a)
    (packed : Prints src (fun a=>words (w a) (n a) (x a))) :
    Prints src (fun a=>encode (w a) (x a (i a))) := by
  let ns := fun a : A => ![w a*i a,w a]
  have fields (j : Fin 2) : Prints src (fun a=>tally (ns a j)) := by
    fin_cases j
    · exact ChoiceGrid.multiply width idx
    · exact width
  have prep := NativeDfsControl.Files.frame src (by decide : 2≤252) ns _ fields packed
  obtain ⟨D,o,f,U,e,run_,got⟩ :=
    PermissionExposedSliceFile.ordinary (.empty : Family 2) (by decide) (.var 0) (.var 1)
  apply prep.raw run_
  intro a
  apply (got (ns a) (words (w a) (n a) (x a))).trans
  change view (memory (words (w a) (n a) (x a))) (w a*i a) (w a) = _
  simpa only [Nat.zero_add] using
    (field (w a) (n a) 0 (i a) (x a) _ (hi a) (memory_view _))

#print axioms read
end Paper7.DiagonalClockAudit.HistogramSlice
