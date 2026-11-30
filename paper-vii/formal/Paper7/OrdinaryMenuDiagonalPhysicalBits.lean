import Paper7.OrdinaryMenuDiagonalMeasuredModulus
import Paper7.OrdinaryMenuDiagonalMaskBit
import Paper7.AlgebraProbeBits

/-! Scalar lowest-bit comparison of both legal placements on the same
chronological signed formula, the same field points and the same genuine
working precisions. Every coordinate of every hidden return is zero. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.Literal.Geometry
open NativeNetwork NativePackets NativeMesh NativeShadow NativeFinite NativeOrder NativeScalar TruncatedProbeMenu
open DefinitionalCNF CNFCloning OrdinaryPermissions OrdinaryMenuPublic
open scoped Classical
private theorem bitFromDown {A I:Type} [CommRing A] [Algebra Base A] [Fintype I] (basis:Module.Basis I Base A)
    {w:ℕ} (le:1≤w) (z:NativeWords.Word A w) (i:I) (zero:down le z=0):
    (coord basis w z i).val.testBit 0=false:=by
  have reduced:=down_coord basis le z i
  have q:coord basis 1 0 i=0:=(ProbeBits.coord basis 1 i).map_zero
  rw [zero,q,EffectivePrecision.narrow_val] at reduced
  let u:=coord basis w z i
  have v:((u.val:FinitePrecision.Word 1).val)=0:=(congrArg (fun n:FinitePrecision.Word 1=>n.val) reduced.symm).trans ZMod.val_zero
  rw [ZMod.val_natCast] at v
  change u.val%2=0 at v
  simp [u,Nat.testBit_zero] at v ⊢
  omega

variable {X:Type} [Fintype X] (H:Geometry X) (G:CNF X) (eq_:incidences H.shape=incidences G)
abbrev hiddenPrinted:=H.hiddenNative (R:=Coeff H.spec.f 1) G eq_ H.nativePoints H.separatedPoints
abbrev physicalBasis:=twoBasis H.spec.monic H.positive_degree 1
abbrev physicalOrder:=numericOrder H.spec.monic H.positive_degree 1
theorem hiddenGroupDigits (q:ℕ) (t:(H.hiddenPrinted G eq_).Point) (j:(H.hiddenPrinted G eq_).Probe)
    (β:(H.hiddenPrinted G eq_).Choice q t) (g:Fin 64) (i:Fin H.spec.f.natDegree × Fin 1):
    (coord H.physicalBasis _ (NativeWords.reduce (Coeff H.spec.f 1) ((H.hiddenPrinted G eq_).index q t+1)
      (NativePublicTerminal.lift H.physicalOrder (H.hiddenPrinted G eq_) H.physicalBasis q t j β g)) i).val.testBit 0=false:=
  bitFromDown _ (Nat.succ_le_succ (Nat.zero_le _)) _ _ (H.every_group_bit G eq_ H.nativePoints H.separatedPoints H.physicalOrder H.physicalBasis q t j β g)

theorem hiddenProbeDigits (q:ℕ) (t:(H.hiddenPrinted G eq_).Point) (j:(H.hiddenPrinted G eq_).Probe)
    (i:Fin H.spec.f.natDegree × Fin 1):
    (coord H.physicalBasis _ (ProbeAccess.word H.physicalOrder (H.hiddenPrinted G eq_) q t j) i).val.testBit 0=false:=
  bitFromDown _ (Nat.succ_le_succ (Nat.zero_le _)) _ _ (H.every_probe_bit G eq_ H.nativePoints H.separatedPoints H.physicalOrder q t j)
end Paper7.OrdinaryMenuDiagonal.Literal.Geometry
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.hiddenGroupDigits
#print axioms Paper7.OrdinaryMenuDiagonal.Literal.Geometry.hiddenProbeDigits
