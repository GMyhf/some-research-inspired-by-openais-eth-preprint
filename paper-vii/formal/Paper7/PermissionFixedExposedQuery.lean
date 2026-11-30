import Paper7.PermissionFixedEmptyPath
import Paper7.PermissionFixedTotalExposed

/-! The complete signed nonreflected ordinary request and the two
bottom-bit readings share exactly the same geometry and positive filler
signs. A malformed program has zero counted witnesses. -/
noncomputable section
namespace Paper7.PermissionFixedExposedQuery
open DefinitionalCNF CNFCloning PermissionFixedTotalModels PermissionFixedTotalModels.Instance
open PermissionFixedPhysicalMap PermissionFixedSingleFile PermissionExposedNamedIncidence PermissionExposedNativeQueries
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
abbrev point (I:Instance) (C e:ℕ):=zero_ (Fintype.card (Position (I.target C e)))
abbrev core_ (I:Instance) (C e:ℕ):=core (I.target C e) (point I C e)
abbrev layout (I:Instance) (C e:ℕ):=geometry (I.target C e) (PermissionFixedTotalExposed.small I C e) (PermissionFixedTotalExposed.three I C e) (point I C e)
def request_ (I:Instance) (C e:ℕ):=sample_ (I.target C e) (PermissionFixedTotalExposed.small I C e) (PermissionFixedTotalExposed.three I C e) (point I C e)
def file_ (C e:ℕ) (I:Instance):Input:=Fields.word (PermissionExposedDoubleWire.wire (request_ I C e))
theorem physical (C e:ℕ):Computed PermissionFixedTotalHost.raw (file_ C e):=by
  obtain ⟨M,o,f,A,k,clock,reads⟩:=PermissionFixedSingleFile.original
  apply compose (PermissionFixedTotalHost.indexed C e) (from_total _ _ M o f A k clock ?_)
  intro I;have size_:=PermissionFixedNamedBridge.Instance.fits (I.target C e) (PermissionFixedPhaseDegree.used (I.base C e))
  have h:=reads _ (I.target C e) (PermissionFixedTotalExposed.small I C e) (PermissionFixedTotalExposed.three I C e) size_
  rw [←Fields.word_bits (f _)];exact congrArg Fields.word h
theorem original:∃C e:ℕ,Computed PermissionFixedTotalHost.raw (file_ C e) ∧ ∀(I:Instance) (depth p H dt:ℕ),
    let G:=core_ I C e;let g:=layout I C e;let w:=PermissionExposedRun.precision G p H dt
    let pol:=fun _:ExposureSeats.Units g.slot=>true
    (PermissionExposedWord.child G g.slot g.good g.l g.c g.load 0 pol (w-1+1) depth).val%2=I.count%2 ∧
    (PermissionExposedProbe.probe G g.slot g.good pol (w-1+1)).val%2=I.count%2 ∧ w-1+1=w:=by
  obtain ⟨C,e,count⟩:=Instance.counted
  refine ⟨C,e,physical C e,?_⟩;intro I depth p H dt
  let F:=I.target C e;let G:=core_ I C e;let g:=layout I C e;let w:=PermissionExposedRun.precision G p H dt
  let pol:=fun _:ExposureSeats.Units g.slot=>true
  have counted:Nat.card {x//Holds G x}=I.count:=(PermissionFixedEmptyPath.sample_count F (PermissionFixedPhaseDegree.used (I.base C e))).trans (count I)
  exact ⟨(PermissionFixedMinusOneParity.child G g pol (w-1) depth).trans (congrArg (·%2) counted),
    (PermissionFixedMinusOneParity.full G g pol (w-1)).trans (congrArg (·%2) counted),GlobalParityNativeAddress.width G p H dt⟩
#print axioms original
end Paper7.PermissionFixedExposedQuery
end
