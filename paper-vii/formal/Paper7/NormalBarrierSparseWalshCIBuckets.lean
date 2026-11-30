import Paper7.NormalBarrierSparseWalshCITransform
import Paper7.NormalBarrierQuotientShifts

/-! Each condenser seed gives a binary linear map. All its bucket sums
are obtained from a single transform on the shorter cube, even when
the map is not onto. The queries are the transpose of the seed map. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI
open QuadraticVerifier TraceSlices QuotientRecovery FastWalsh
open scoped BigOperators Classical

def transpose (h : X w→ₗ[F]X r) (a : X r) : X w := (dual w).symm ((dual r a).comp h)

theorem transpose_dot (h : X w→ₗ[F]X r) (a : X r) (v : X w) :
    dot (transpose h a) v=dot a (h v) := by
  rw [←dual_apply,transpose,(dual w).apply_symm_apply,LinearMap.comp_apply,dual_apply]

def bucket (h : X w→ₗ[F]X r) (f : X w→ℤ) (y : X r) := ∑v,if h v=y then f v else 0

theorem hashed (h : X w→ₗ[F]X r) (f : X w→ℤ) (a : X r) :
    coefficient (bucket h f) a=coefficient f (transpose h a) := by
  simp only [coefficient,bucket,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp [ite_mul,transpose_dot]

theorem symmetric (x y : X w) : dot x y=dot y x := Finset.sum_congr rfl (fun _ _=>mul_comm ..)

theorem orthogonal (a b : X r) : (∑v:X r,phase (dot v a)*phase (dot v b))=if a=b then (2:ℤ)^r else 0 := by
  have reindex:=Equiv.sum_comp (dual r) (fun f:Form r=>phase (f a)*phase (f b))
  simp only [dual_apply] at reindex
  exact reindex.trans (kernel_orthogonal a b)

theorem duplicate (f : X r→ℤ) (y : X r) : coefficient (coefficient f) y=(2:ℤ)^r*f y := by
  simp only [coefficient,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  conv_lhs => enter [2,x,2,a];rw [symmetric y a]
  simp_rw [←Finset.mul_sum,orthogonal,mul_ite,mul_zero]
  simp [mul_comm]

theorem recover_bucket (h : X w→ₗ[F]X r) (f : X w→ℤ) (y : X r) :
    coefficient (fun a=>coefficient f (transpose h a)) y=(2:ℤ)^r*bucket h f y := by
  simp_rw [←hashed];exact duplicate _ _

def testBit (i : Fin w) (f : X w→ℤ) (v : X w) := if v i=0 then 0 else f v

theorem dot_mark (a : X w) (i : Fin w) (v : X w) : dot (a+unit i) v=dot a v+v i := by
  rw [show dot (a+unit i) v=dot a v+dot (unit i) v from dot_add ..]
  simp [dot,unit,ite_mul]

theorem bit_shift (f : X w→ℤ) (a : X w) (i : Fin w) :
    2*coefficient (testBit i f) a=coefficient f a-coefficient f (a+unit i) := by
  simp only [coefficient,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [dot_mark,phase_product]
  unfold testBit
  by_cases z:v i=0 <;> by_cases t:dot a v=0 <;> simp [z,t,phase] <;> ring

theorem doubled_bit_bucket (h : X w→ₗ[F]X r) (f : X w→ℤ) (y : X r) (i : Fin w) :
    coefficient (fun a=>coefficient f (transpose h a)-coefficient f (transpose h a+unit i)) y=
      2*((2:ℤ)^r*bucket h (testBit i f) y) := by
  simp_rw [←bit_shift]
  rw [←recover_bucket]
  have scale (g : X r→ℤ) : coefficient (fun a=>2*g a) y=2*coefficient g y := by
    simp only [coefficient,mul_assoc,Finset.mul_sum]
  exact scale _

theorem boolean_read (C : X w→Bool) (x : X w) : coefficient (walsh C) x=(2:ℤ)^w*indicator C x :=
  inverse_sum C x

end Paper7.NormalBarrier.SparseWalshCI
#print axioms Paper7.NormalBarrier.SparseWalshCI.recover_bucket
#print axioms Paper7.NormalBarrier.SparseWalshCI.doubled_bit_bucket
