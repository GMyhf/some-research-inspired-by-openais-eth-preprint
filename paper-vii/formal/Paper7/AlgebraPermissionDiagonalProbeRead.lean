import Paper7.AlgebraPermissionDiagonalProbe

/-! Source-width ordinary data are recovered from the actual full
probe alone, including all outside-group filler columns. -/
namespace Paper7.PermissionDiagonalProbeRead
open DefinitionalCNF CNFCloning PermissionDiagonalGeometry PermissionDiagonalOriginal PermissionDiagonalSource
  PermissionUniversalSoft PermissionUniversalPath PermissionUniversalAugmentedSize
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] [DecidableEq V] (F:CNF V)
local notation "G₀" => encode F
local notation "n" => Fintype.card V
local notation "j" => Fintype.card V+1
theorem original (p H dt:ℕ):
    let w:=sourceWidth G₀ j p H dt
    PermissionUniversalPathRead.read w (n+2) (k₀ G₀ j) (PermissionDiagonalProbe.exterior G₀ j w+b₃ G₀ j w)
      (b₅ G₀ j) 0 (old G₀) (PermissionDiagonalProbe.probe G₀ j w)=Fintype.card {x:V→Bool // Holds F x}:=by
  let w:=sourceWidth G₀ j p H dt
  change PermissionUniversalPathRead.read w (n+2) _ _ _ 0 _ (PermissionDiagonalProbe.probe G₀ j w)=_
  have zero:(2:FinitePrecision.Word w)^w=0:=by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ZMod.natCast_self (2^w))
  have nil:(2:FinitePrecision.Word w)^(w+1)=0:=by rw [pow_succ,zero,zero_mul]
  rw [PermissionDiagonalProbe.physical G₀ j w w nil]
  have b:=budget G₀ j
  exact PermissionUniversalPathRead.original (formula G₀) n j (k₀ G₀ j)
    (PermissionDiagonalProbe.exterior G₀ j w+b₃ G₀ j w) (b₅ G₀ j) 0 (mass_ G₀ j) w _
    (PermissionUniversalFormula.boolean_rows G₀ (PermissionUniversalSize.positive_occ F))
    (by rw [PermissionUniversalFormula.models,Fintype.card_congr (solutionEquiv F)])
    (PermissionUniversalFormula.limit F) (by omega) b.1 b.2
    (by unfold mass_ PermissionUniversalSchedule.mass;positivity) (precision G₀ j p H dt)

#print axioms original
end Paper7.PermissionDiagonalProbeRead
