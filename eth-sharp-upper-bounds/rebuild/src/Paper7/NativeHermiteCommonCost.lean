import Paper7.NativeHermiteCommonWidth
import Paper7.NativeDfsFileArguments
import Paper7.NativeDfsOriginBudget

namespace Paper7.NativeHermiteMachine.Mesh
open NativeMesh HermiteEmitter CircuitLanguages CircuitLanguages.Preparation FiniteControl ReductionLanguages

theorem order_size (M u:ℕ) (hu:u≤M):maxOrder M u≤4*M:=by
  have le_:=Nat.div_mul_le_self (3*M+u-1) u
  change (3*M+u-1)/u*u≤4*M
  omega

theorem row_width_mono {Q Q' H H' a a':ℕ} (q:Q≤Q') (h:H≤H') (b:a≤a'):
    outputWidth Q H a≤outputWidth Q' H' a':=by
  unfold outputWidth heightExponent rowSize
  gcongr

def widthEnvelope (z:ℕ):ℕ:=outputWidth (2*z) (4*z) z*(4*z)+(z+1)*(4*z)+8*(4*z)*z+8*z*(z+1)

theorem common_polynomial:∃C d:ℕ,∀M a u:ℕ,u≤M→
    commonWidth M a u≤C*(M+2^a+a+u+1)^d:=by
  have poly_:PolyBound widthEnvelope:=by
    unfold widthEnvelope outputWidth heightExponent rowSize
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul
  obtain ⟨C,d,pay⟩:=poly_
  refine ⟨C,d,?_⟩
  intro M a u hu
  let n:=M+2^a+a+u
  have m:M≤n:=((Nat.le_add_right M (2^a)).trans (Nat.le_add_right _ a)).trans (Nat.le_add_right _ u)
  have ax:a≤n:=(Nat.le_add_left a (M+2^a)).trans (Nat.le_add_right _ u)
  have l:2^a≤n:=((Nat.le_add_left (2^a) M).trans (Nat.le_add_right _ a)).trans (Nat.le_add_right _ u)
  have ht:height M u≤4*n:=by
    have lo:=Nat.div_le_self (3*M+u-1) u
    change (3*M+u-1)/u≤4*n
    unfold n
    omega
  have ord:maxOrder M u≤4*n:=(order_size M u hu).trans (Nat.mul_le_mul_left 4 m)
  have q:2^(a+1)≤2*n:=by rw [pow_succ'];exact Nat.mul_le_mul_left 2 l
  have rw_:outputWidth (2^(a+1)) (maxOrder M u) a≤outputWidth (2*n) (4*n) n:=row_width_mono q ord ax
  have high:commonWidth M a u≤widthEnvelope n:=by
    unfold commonWidth widthEnvelope
    gcongr
  exact high.trans (pay n)

theorem original_width (M a u:ℕ):NativeDfsOrigin.rowWidth a u M=commonWidth M a u+1:=by
  unfold NativeDfsOrigin.rowWidth commonWidth maxOrder
  ring

theorem original_polynomial:∃C d:ℕ,∀M a u:ℕ,u≤M→
    NativeDfsOrigin.rowWidth a u M≤C*(M+2^a+a+u+1)^d:=by
  obtain ⟨C,d,pay⟩:=common_polynomial
  refine ⟨C+1,d,?_⟩
  intro M a u hu
  rw [original_width,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (pay M a u hu) (Nat.one_le_pow _ _ (Nat.zero_lt_succ _))

end Paper7.NativeHermiteMachine.Mesh
#print axioms Paper7.NativeHermiteMachine.Mesh.common_polynomial
