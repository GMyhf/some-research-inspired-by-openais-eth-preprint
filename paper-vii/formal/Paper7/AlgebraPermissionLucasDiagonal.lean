import Paper7.AlgebraPermissionLucasPort
import Paper7.AlgebraPermissionDiagonalProbeRead

/-! The fixed response transducer recovers the ordinary source count
from the actual minus-one diagonal child or the complete native probe
on the same instance. Both uses obtain their divisibility and signed
range from the original packet calculation. -/
namespace Paper7.PermissionLucasDiagonal
open FinitePrecision DefinitionalCNF CNFCloning SourceFormula PermissionDiagonalGeometry PermissionDiagonalOriginal
  PermissionDiagonalSource PermissionUniversalAugmentedSize PermissionUniversalSoft PermissionUniversalPath
  CircuitLanguages Preparation ReductionLanguages
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] [DecidableEq V] (F:CNF V)
local notation "G₀" => encode F
local notation "N" => Fintype.card V
local notation "J" => Fintype.card V+1
local notation "ct" => Fintype.card {x:V→Bool // Holds F x}

theorem child (f:Input→Input) (uses:PermissionLucasPort.Reads f) (r p H dt:ℕ):
    let w:=sourceWidth G₀ J p H dt
    Fields.bits (f (PermissionLucasPort.input w (N+2) (k₀ G₀ J) (b₃ G₀ J w) (b₅ G₀ J) 0
      (old G₀) N (word G₀ J w r)))=BitStream.low (N+1) ct []:=by
  let w:=sourceWidth G₀ J p H dt
  let y:=soft (formula G₀) (mat^(J+1))
  have size:=PermissionDiagonalGeometry.precision G₀ J p H dt
  have paid:=PermissionDiagonalOriginal.budget G₀ J
  have row:=PermissionUniversalFormula.boolean_rows G₀ (PermissionUniversalSize.positive_occ F)
  have pos:0<mass_ G₀ J:=by unfold mass_ PermissionUniversalSchedule.mass;positivity
  have fit:=PermissionUniversalPathHeight.fits J (k₀ G₀ J) (mass_ G₀ J) w (formula G₀) row paid.1 paid.2 pos size
  have positive:0<w:=lt_of_le_of_lt (Nat.zero_le _) size
  have run:=uses w (N+2) (k₀ G₀ J) (b₃ G₀ J w) (b₅ G₀ J) 0 (old G₀) N (word G₀ J w r) y
    positive le_rfl fit (PermissionDiagonalOriginal.physical G₀ J w r)
  exact run.trans (congrArg (fun a:ℕ=>BitStream.low (N+1) a []) (PermissionDiagonalSource.ordinary F r p H dt))

theorem probe (f:Input→Input) (uses:PermissionLucasPort.Reads f) (p H dt:ℕ):
    let w:=sourceWidth G₀ J p H dt
    Fields.bits (f (PermissionLucasPort.input w (N+2) (k₀ G₀ J)
      (PermissionDiagonalProbe.exterior G₀ J w+b₃ G₀ J w) (b₅ G₀ J) 0 (old G₀) N (PermissionDiagonalProbe.probe G₀ J w)))=
      BitStream.low (N+1) ct []:=by
  let w:=sourceWidth G₀ J p H dt
  let y:=soft (formula G₀) (mat^(J+1))
  have size:=PermissionDiagonalGeometry.precision G₀ J p H dt
  have paid:=PermissionDiagonalOriginal.budget G₀ J
  have fit:=PermissionUniversalPathHeight.fits J (k₀ G₀ J) (mass_ G₀ J) w (formula G₀)
    (PermissionUniversalFormula.boolean_rows G₀ (PermissionUniversalSize.positive_occ F)) paid.1 paid.2
    (by unfold mass_ PermissionUniversalSchedule.mass;positivity) size
  have zero:(2:Word w)^w=0:=by simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ZMod.natCast_self (2^w))
  have nil:(2:Word w)^(w+1)=0:=by rw [pow_succ,zero,zero_mul]
  have run:=uses w (N+2) (k₀ G₀ J) (PermissionDiagonalProbe.exterior G₀ J w+b₃ G₀ J w) (b₅ G₀ J) 0
    (old G₀) N (PermissionDiagonalProbe.probe G₀ J w) y (Nat.zero_le _ |>.trans_lt size) le_rfl fit
    (PermissionDiagonalProbe.physical G₀ J w w nil)
  exact run.trans (congrArg (fun a:ℕ=>BitStream.low (N+1) a []) (PermissionDiagonalProbeRead.original F p H dt))

#print axioms child
#print axioms probe
end Paper7.PermissionLucasDiagonal
