import Paper7.NativeMersenneScalarOutput
import Paper7.NativePhysicalStreamMap

/-! For scalar words the original monic polynomial is X. The entire
source ring payload therefore has a single low unit bit and genuine
zero bits in every other position. -/
noncomputable section
namespace Paper7.NativeMersenne.Machine
open FinitePrecision NativeBinary PermissionJetRingRegisters PermissionCoordinateInput PermissionCompanionPolynomial
  NativePhysicalSlots.Stream TruncatedProbeMenu Polynomial
open scoped Polynomial

theorem scalar_payload (w:ℕ) (pos:0<w):
    payload (X:Base[X]) monic_X (n:=0) natDegree_X w 1=true::List.replicate (2*w-1) false:=by
  have base_:array (X:Base[X]) monic_X (n:=0) natDegree_X (1:AlgebraWord (X:Base[X]) w 1) 0 0=1:=by
    simpa only [map_one] using first_base (X:Base[X]) monic_X (n:=0) natDegree_X w 1 (by decide) 1
  have split:payload (X:Base[X]) monic_X (n:=0) natDegree_X w 1=NativeBinary.encode w 1++NativeBinary.encode w 0:=by
    simp [payload,NativeJetBinaryPower.sourceFile,PermissionJetInverseSource.file,xBlock,words,PermissionCompanionPolynomial.coeffs,base_]
  obtain ⟨v,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [split,show (1:Word (v+1))=((1:ℕ):Word (v+1)) by simp,show (0:Word (v+1))=((0:ℕ):Word (v+1)) by simp,
    encode_cast,encode_cast,low_zero]
  change (true::BitStream.low v 0 [])++List.replicate (v+1) false=true::List.replicate (2*(v+1)-1) false
  simp only [low_zero,List.cons_append,←List.replicate_add, Nat.add_comm v (v+1)]
  congr 2;omega

end Paper7.NativeMersenne.Machine
#print axioms Paper7.NativeMersenne.Machine.scalar_payload
