import Paper7.GlobalParityMomentDeterminant
import Paper7.AlgebraPermissionTransferGramDet
import Paper7.NativeDfsFileArguments
import Paper7.NativePhysicalStreamFile
import Paper7.QuadraticVerifierRankTape

/-! The signed determinant of each lifted Boolean matrix is computed by
all original Bareiss rounds. A real file read extracts its low bit,
which equals the regularity bit of the original extension-field block. -/
noncomputable section
namespace Paper7.GlobalParityMoment
open GlobalParityBinaryQuadratic QuadraticVerifier.RankReduction.Tape FinitePrecision
open NativeBinary NativeDfsControl.Files PermissionGaussianCapacity PermissionGaussianMinors
open NativePhysicalSlots.Stream WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
theorem low_residue (s:ℕ) (z:ℤ):((z:FinitePrecision.Word (s+1))).val%2=(z:F).val:=by
  let u:FinitePrecision.Word (s+1):=z
  let φ:FinitePrecision.Word (s+1)→+*F:=ZMod.castHom (show 2∣2^(s+1) by rw [pow_succ];exact dvd_mul_left ..) _
  have h:(u.val:F)=z:=calc
    _=φ (u.val:FinitePrecision.Word (s+1)) :=(map_natCast φ _).symm
    _=φ u:=by rw [ZMod.natCast_zmod_val]
    _=_:=map_intCast φ z
  simpa only [ZMod.val_natCast] using congrArg ZMod.val h
theorem lowest_cell {m:ℤ→Bool} (z:ℤ) (a s:ℕ) (h:view m a (s+1)=encode (s+1) (z:FinitePrecision.Word (s+1))):m a=bit (z:F):=by
  have at_:=congrArg List.head? h
  change some (m a)=some (decide (((z:FinitePrecision.Word (s+1))).val%2=1)) at at_
  rw [Option.some.inj at_,low_residue];unfold bit
  rcases GlobalParityCoordinates.bit (z:F) with e|e <;>rw [e] <;>decide
structure Determinant where
  n:ℕ
  z:ZSquare n
  bounded:Height z 0
def Determinant.ns (q:Determinant):Fin 2→ℕ:=![q.n,0]
def Determinant.bytes (q:Determinant):=PermissionGaussianBoot.file (precision q.n 0+1) q.z
def Determinant.src (q:Determinant):=RawFamily.binarySource (by decide:2≤252) q.ns q.bytes
theorem det_file:Prints (fun q=>Fields.bits (Determinant.src q)) (fun q=>[bit (q.z.det:F)]):=by
  let dst:Term 2:=PermissionTransferGramDet.outT (.var 0) (.var 1)
  obtain ⟨D,o,f,C,e,clock,done_⟩:=physical (by decide:2≤252) PermissionGaussianMachine.family
    (interval dst (.constant 1)) (.constant 1) (dst.plus (.constant 1))
  apply (copy (fun q=>Fields.bits (Determinant.src q))).raw clock;intro q
  let v:=q.ns
  let m:=rows 0 (memory q.bytes) (PermissionGaussianMachine.family.rows v)
  have col:dst.eval v=PermissionGaussianMachine.output q.n 0:=PermissionTransferGramDet.out_eval .. 
  have checked:view m (dst.eval v) (precision q.n 0+1)=encode _ (q.z.det:FinitePrecision.Word (precision q.n 0+1)):=by
    rw [col];dsimp only [m];rw [PermissionGaussianMachine.printed];exact PermissionGaussianMachine.result _ _ q.z q.bounded
  have bytes:=done_ v q.bytes (show 0<1 by decide)
  refine bytes.trans ((interval_ dst (.constant 1) 1 v m ((dst.plus (.constant 1)).eval v) le_rfl le_rfl).trans ?_)
  change [m (dst.eval v)]=[bit (q.z.det:F)]
  rw [lowest_cell q.z.det _ _ checked]
#print axioms det_file
end Paper7.GlobalParityMoment
end
