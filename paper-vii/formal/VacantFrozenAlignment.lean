import VacantSeatSerialization
import Paper7.AlgebraPermissionDiagonalSlots
import Paper7.NativePhysicalGraphBytes
import Paper7.FinitePrecisionUniversalBits

/-! Actual named byte-schema comparison.
Requires a pinned CP131 dependency replay. -/
namespace Paper7.DiagonalFrontend.VacantAlignment
open SourceSeats ExposureSeats NativePhysicalSlots NativePhysicalSlots.File
open CircuitEncoding.Code
open VacantSeats

theorem msb_field (w a : ℕ) (fits : a<2^w) :
    addressMSB w a=CircuitEncoding.Code.field w a := by
  unfold addressMSB CircuitEncoding.Code.field
  apply congrArg List.ofFn
  funext i
  exact (UniversalGenerator.digits_bit w a fits i).symm

theorem row_schema {a B E:ℕ} (loc:Locations a B E) (Y X:Fin E→Bool) (i:Fin E) :
    rowBytes B.size a (loc i).1.val (loc i).2.val (Y i) (X i)=
      NativePhysicalSlots.File.edgeRow loc Y X i.val := by
  simp only [rowBytes,NativePhysicalSlots.File.edgeRow,edgeIndex,bitAt,i.isLt,dif_pos,if_true]
  rw [msb_field B.size _ ((loc i).1.isLt.trans (Nat.size_le.mp le_rfl)),
    msb_field a _ (loc i).2.isLt,List.append_assoc]
  simp

/-
Remaining frozen binding (not accepted assertions):
* Encode both words by finFunctionFinEquiv and show swapZero agrees with flip.
* Show vacant membership from contiguous Fin.castLEEmb in DiagonalGeometry.ids,
  then apply PermissionDiagonalSlots.empty, regular, lowPair, splitPosition.
* Choose exact native query input adapter and prove edge-ID transport across the
  union of old/bridge/regular reserved and vacant portions.
-/
end Paper7.DiagonalFrontend.VacantAlignment
