import Paper7.NormalBarrierBucketFile
import Paper7.NativeDfsFrozenLayout
import Paper7.NativeDfsExtensionProfile

/-! Physical printer for a zero row or an indicated histogram monomial.
The declared coefficient precision is not confused with the jet length.
This module does not assert that §30.14's actual row classifier is available. -/
noncomputable section
namespace Paper7.DiagonalClockAudit.HistogramEntryFile
open NativeDfsControl.Files NativeBinary NativeValueOracle WordClass.Physical
open PermissionCoordinateInput
open NormalBarrier.Isolation.BucketFile

def coeff (w k i : ℕ) (ok : Bool) : FinitePrecision.Word w :=
  ((NativeDfsExtension.literal (ok && decide (i=k))).val : FinitePrecision.Word w)

theorem bitrow (w : ℕ) (b : Bool) (hw : 1≤w) :
    List.ofFn (fun i : Fin w => b && decide (i.val=0)) =
    encode w (((NativeDfsExtension.literal b).val : FinitePrecision.Word w)) := by
  rw [NativeDfsLeaf.FrozenInput.extension 1 w hw,NativeDfsExtension.unit_byte]
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,List.length_singleton,List.length_replicate]
    omega
  · intro i h h'
    by_cases zero : i=0
    · subst i
      simp
    · have nz : ¬i < [b].length := by simp; omega
      rw [List.getElem_append_right (Nat.le_of_not_lt nz)]
      simp [zero]

theorem print {A : Type} (src : A→Word) (w ell pow : A→ℕ) (ok : A→Bool)
    (W : Num src w) (L : Num src ell) (P : Num src pow) (Y : Flag src ok)
    (pos : ∀ a,1≤w a) :
    Prints src (fun a=>words (w a) (ell a) (fun i=>coeff (w a) (pow a) i (ok a))) := by
  let help := indexed src ell
  have index : Num help (fun a=>a.2.val) := (copy help).second
  have allowed : Flag help (fun a=>ok a.1 && decide (a.2.val=pow a.1)) :=
    ChoiceGrid.and_ ((copy help).first.then_ (Y.reindex Sigma.fst))
      (equal_numbers index ((copy help).first.then_ (P.reindex Sigma.fst)))
  let flag : At ell→Bool := fun a=>ok a.1 && decide (a.2.val=pow a.1)
  let wid : At ell→ℕ := w ∘ Sigma.fst
  let stripes := indexed help wid
  have within : Flag stripes (fun a=>flag a.1 && decide (a.2.val=0)) :=
    ChoiceGrid.and_ ((copy stripes).first.then_ (allowed.reindex Sigma.fst))
      (equal_numbers (copy stripes).second (constant stripes (tally 0)))
  have run := vector help wid (fun a i=>flag a && decide (i.val=0))
    ((copy help).first.then_ (W.reindex Sigma.fst)) within
  have row : Prints help (fun a=>encode (w a.1) (coeff (w a.1) (pow a.1) a.2.val (ok a.1))) :=
    run.congr (fun a=>bitrow _ (flag a) (pos a.1))
  apply (ChoiceGrid.collect src ell (fun a i=>encode (w a) (coeff (w a) (pow a) i.val (ok a))) L row).congr
  intro a
  simp only [words,←List.map_coe_finRange,List.flatMap_map]

#print axioms bitrow
#print axioms print
end Paper7.DiagonalClockAudit.HistogramEntryFile
