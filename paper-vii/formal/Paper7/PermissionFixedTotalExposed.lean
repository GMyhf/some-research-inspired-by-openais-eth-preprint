import Paper7.PermissionFixedTotalHost
import Paper7.PermissionFixedMinusOneParity
import Paper7.AlgebraPermissionExposedNativeHost
import Paper7.PermissionBareSliceExport

/-! The very same initially charged fixed program produces every seat of
the nonreflected layout. Both bottom-bit readings use that seat table
and all the original frozen zero-mode parameters. -/
noncomputable section
namespace Paper7.PermissionFixedTotalExposed
open DefinitionalCNF CNFCloning PermissionFixedTotalModels PermissionFixedTotalModels.Instance
open PermissionFixedPhysicalMap WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation Relativized Counter ReductionLanguages
open scoped Classical
theorem three (I:Instance) (C e:ℕ):∀c∈I.target C e,c.length≤3:=PermissionFixedPhaseDegree.three _
  (PermissionFixedNamedCNF.arity (I.circ C e) I.buf I.public_ I.space)
theorem small (I:Instance) (C e:ℕ):∀v,Fintype.card (Fiber (I.target C e) v)≤3:=by
  intro v;rw [NormalBarrier.CircuitOrdinary.occurrences_card];exact (PermissionFixedPhaseDegree.numeric_degree (I.base C e) v).2
abbrev geometry (I:Instance) (C e:ℕ):=PermissionExposedNativeSlots.geo (I.target C e) (small I C e) (three I C e)
def table (I:Instance) (C e:ℕ):=PermissionExposedNativeHost.record (I.target C e) (small I C e) (three I C e)
def pair_ (C e:ℕ) (I:Instance):Input:=Fields.word (Tagged.pairWord (table I C e) (PermissionIndexedFile.write (I.target C e)))
theorem printed (C e:ℕ):Computed PermissionFixedTotalHost.raw (pair_ C e):=by
  obtain ⟨M,o,f,A,d,run_,value⟩:=PermissionBareSliceFile.file PermissionExposedNativeHost.program
    PermissionExposedNativeHost.start PermissionExposedNativeHost.length_
  have from_core:Computed (PermissionFixedTotalHost.native C e) (fun I=>Fields.word (table I C e)):=by
    apply from_total _ _ M o f A d run_;intro I
    have size_:=PermissionFixedNamedBridge.Instance.fits (I.target C e) (PermissionFixedPhaseDegree.used (I.base C e))
    have eq:Fields.bits (f (PermissionFixedTotalHost.native C e I))=table I C e:=
      (value _ _ size_).trans (PermissionExposedNativeHost.computed _ (small I C e) (three I C e))
    rw [←Fields.word_bits (f _)];exact congrArg Fields.word eq
  apply compose (PermissionFixedTotalHost.indexed C e)
  simpa only [PermissionFixedTotalHost.native,Fields.bits_word,pair_] using pack from_core
theorem original:∃C e:ℕ,Computed PermissionFixedTotalHost.raw (pair_ C e) ∧ ∀(I:Instance)
    (pol:ExposureSeats.Units (geometry I C e).slot→Bool) (w depth:ℕ),
    let G:=I.target C e;let g:=geometry I C e
    (PermissionExposedWord.child G g.slot g.good g.l g.c g.load 0 pol (w+1) depth).val%2=I.count%2 ∧
    (PermissionExposedProbe.probe G g.slot g.good pol (w+1)).val%2=I.count%2:=by
  obtain ⟨C,e,counts⟩:=Instance.counted
  refine ⟨C,e,printed C e,?_⟩;intro I pol w depth
  exact ⟨(PermissionFixedMinusOneParity.child _ _ _ _ _).trans (congrArg (·%2) (counts I)),
    (PermissionFixedMinusOneParity.full _ _ _ _).trans (congrArg (·%2) (counts I))⟩
#print axioms original
end Paper7.PermissionFixedTotalExposed
end
