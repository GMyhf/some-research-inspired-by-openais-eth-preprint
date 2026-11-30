import Paper7.AlgebraPermissionLucasMarkedPort
import Paper7.AlgebraPermissionDiagonalMarked

/-! The actual marked diagonal and four-slot words go to the fixed
ordinary marker-removal machine. The input-dependent marker, the
inverse, and the stripped count are derived from the ordinary file. -/
namespace Paper7.PermissionLucasMarkedOriginal
open FinitePrecision DefinitionalCNF CNFCloning PermissionUniversalSoft PermissionUniversalPath
  PermissionUniversalAugmentedSize PermissionUniversalMarkedCNF CircuitLanguages Preparation ReductionLanguages
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] [DecidableEq V] (F:CNF V)
local notation "G₀" => encode F
local notation "Gm" => marked (encode F)
local notation "N" => Fintype.card V
local notation "ct" => Fintype.card {x:V→Bool // Holds F x}

omit [DecidableEq V] in
theorem marker (d:ℕ):soft (formula Gm) (mat^d)=soft (formula G₀) (mat^d)*PermissionLucasMarker.value d:=by
  rw [factor,←PermissionUniversalMark.spin,PermissionUniversalMark.path_factor];rfl

theorem diagonal (f:Input→Input) (uses:PermissionLucasMarkedPort.Reads f) (r p P dt:ℕ):
    let j:=N+1
    let w:=PermissionDiagonalSource.sourceWidth Gm j p P dt
    let raw:=PermissionDiagonalOriginal.word Gm j w r
    Fields.bits (f (PermissionLucasPort.input w (N+2) (PermissionDiagonalOriginal.k₀ Gm j)
      (PermissionDiagonalOriginal.b₃ Gm j w) (PermissionDiagonalOriginal.b₅ Gm j) 0 (old G₀) N raw))=BitStream.low (N+1) ct []:=by
  let j:=N+1;let d:=N+2;let w:=PermissionDiagonalSource.sourceWidth Gm j p P dt
  let K:=PermissionDiagonalOriginal.k₀ Gm j
  let z:=PermissionDiagonalOriginal.word Gm j w r
  have h:=PermissionDiagonalOriginal.budget Gm j
  have size:=PermissionDiagonalGeometry.precision Gm j p P dt
  have fit:=PermissionUniversalPathHeight.fits j K (PermissionDiagonalGeometry.mass_ Gm j) w (formula Gm)
    (PermissionUniversalFormula.boolean_rows Gm (PermissionUniversalMarkedInstance.used (PermissionUniversalSize.positive_occ F)))
    h.1 h.2 (by unfold PermissionDiagonalGeometry.mass_ PermissionUniversalSchedule.mass;positivity) size
  change 2*((2:ℤ)^K*soft (formula Gm) (mat^d)).natAbs<2^w at fit
  have real:=PermissionDiagonalOriginal.physical Gm j w r
  change z=(((PermissionUniversalPathRead.padding _ _ 0:ℕ):ℤ)*((2:ℤ)^K*soft (formula Gm) (mat^d)):ℤ) at real
  rw [marker F d] at fit real
  have ret:=uses w d K (PermissionDiagonalOriginal.b₃ Gm j w) (PermissionDiagonalOriginal.b₅ Gm j) 0 (old G₀) N z
    (soft (formula G₀) (mat^d)) ((Nat.zero_le _).trans_lt size) le_rfl fit real
  exact ret.trans (congrArg (fun a:ℕ=>BitStream.low (N+1) a []) (PermissionDiagonalMarked.recovered F r p P dt).2)

theorem linear (three:∀c∈F,c.length≤3) (f:Input→Input) (uses:PermissionLucasMarkedPort.Reads f) (r p P dt:ℕ):
    let d:=length_ N;let w:=PermissionUniversalLinearRanges.precision Gm N p P dt
    let g:=PermissionUniversalMarkedLinear.geometry F three
    let raw:=PermissionUniversalLinearChild.word Gm N g w r
    Fields.bits (f (PermissionLucasPort.input w d (PermissionUniversalLinearChild.k0 Gm N)
      (PermissionUniversalLinearChild.b3 Gm N g w) (PermissionUniversalLinearChild.b5 Gm N g) (PermissionUniversalLinearChild.b19 Gm N)
      (old G₀) N raw))=BitStream.low (N+1) ct []:=by
  let d:=length_ N;let w:=PermissionUniversalLinearRanges.precision Gm N p P dt
  let g:=PermissionUniversalMarkedLinear.geometry F three;let K:=PermissionUniversalLinearChild.k0 Gm N
  let z:=PermissionUniversalLinearChild.word Gm N g w r
  have h:=PermissionUniversalLinearRanges.ranges Gm N (PermissionUniversalMarkedLinear.many F)
  have size:=PermissionUniversalLinearRanges.active Gm N p P dt
  have fit:=PermissionUniversalPathHeight.fits (2*pairs N) K (PermissionUniversalAugmentedSize.m Gm N) w (formula Gm)
    (PermissionUniversalFormula.boolean_rows Gm (PermissionUniversalMarkedInstance.used (PermissionUniversalSize.positive_occ F)))
    h.2.2.1 h.2.1 (by unfold PermissionUniversalAugmentedSize.m PermissionUniversalSchedule.mass;positivity) size
  change 2*((2:ℤ)^K*soft (formula Gm) (mat^d)).natAbs<2^w at fit
  have real:=PermissionUniversalLinearChild.physical Gm N g w r
  change z=(((PermissionUniversalPathRead.padding _ _ _:ℕ):ℤ)*((2:ℤ)^K*soft (formula Gm) (mat^d)):ℤ) at real
  rw [marker F d] at fit real
  have ret:=uses w d K (PermissionUniversalLinearChild.b3 Gm N g w) (PermissionUniversalLinearChild.b5 Gm N g)
    (PermissionUniversalLinearChild.b19 Gm N) (old G₀) N z (soft (formula G₀) (mat^d)) ((Nat.zero_le _).trans_lt size)
    (selected N).1 fit real
  exact ret.trans (congrArg (fun a:ℕ=>BitStream.low (N+1) a []) (PermissionUniversalMarkedLinear.recovered F three r p P dt).2)

#print axioms diagonal
#print axioms linear
end
end Paper7.PermissionLucasMarkedOriginal
