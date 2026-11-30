import Paper7.NormalBarrierQuotientSpectrum
import Mathlib.Data.Real.Sqrt

/-! Match the algebraic-dual integer spectrum to bit-vector addresses
and the orthonormal, self-inverse Walsh transform used in Theorem 1. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI
open QuadraticVerifier TraceSlices QuotientRecovery QuotientRecovery.BinaryBasis
open scoped BigOperators Classical

def dual (w : ℕ) : X w ≃ Form w where
  toFun v:=form (packed v)
  invFun:=coeff
  left_inv v := funext (fun i=>(unit_value (packed v) i).trans (entry_packed v i))
  right_inv:=all_forms

theorem dual_apply (v x : X w) : dual w v x=dot v x := by
  change dot (entry (packed v)) x=_
  rw [show entry (packed v)=v from funext (entry_packed v)]

def walsh (C : X w→Bool) (v : X w) : ℤ := walshCoeff C (dual w v)
def support (C : X w→Bool) := Finset.univ.filter (fun v=>walsh C v≠0)
def dht (f : X w→ℝ) (v : X w) : ℝ := (∑x,f x*(phase (dot v x):ℝ))/Real.sqrt ((2:ℝ)^w)
def query (C : X w→Bool) (x : X w) : ℤ := (2:ℤ)^(w/2)*indicator C x

theorem member (C : X w→Bool) (v : X w) : v∈support C ↔ walsh C v≠0 := by simp [support]
theorem support_dual (C : X w→Bool) : (support C).map (dual w).toEmbedding=spectrum C := by
  ext f
  obtain ⟨v,rfl⟩ := (dual w).surjective f
  simp [TraceSlices.spectrum,member,walsh]
theorem support_card (C : X w→Bool) : (support C).card=(spectrum C).card := by
  rw [←support_dual,Finset.card_map]

theorem raw (C : X w→Bool) (v : X w) : walsh C v=FastWalsh.coefficient (indicator C) v := by
  simp only [walsh,walshCoeff,dual_apply,FastWalsh.coefficient,indicator]

theorem zero (C : X w→Bool) : walsh C 0=(accepted C:ℤ) := by
  have dz : dual w 0=0 := by apply LinearMap.ext;intro x;rw [dual_apply];simp [dot]
  exact (congrArg (walshCoeff C) dz).trans (zero_frequency C)

theorem inverse_sum (C : X w→Bool) (x : X w) :
    (∑v,walsh C v*phase (dot x v))=(2:ℤ)^w*indicator C x := by
  have change_:=Equiv.sum_comp (dual w) (fun f:Form w=>walshCoeff C f*phase (f x))
  simp only [dual_apply] at change_
  have swap (v:X w) : dot x v=dot v x := Finset.sum_congr rfl (fun _ _=>mul_comm ..)
  simp_rw [swap]
  exact change_.trans (inversion C x)

theorem root_even (w : ℕ) (even : Even w) : Real.sqrt ((2:ℝ)^w)=(2:ℝ)^(w/2) := by
  obtain ⟨m,rfl⟩:=even
  have halves:(m+m)/2=m:=by omega
  rw [halves,pow_add,←sq,Real.sqrt_sq (by positivity)]

theorem transform_query (C : X w→Bool) (even : Even w) (v : X w) :
    dht (fun x=>(query C x:ℝ)) v=(walsh C v:ℝ) := by
  rw [dht,root_even w even,raw,FastWalsh.coefficient]
  push_cast
  simp only [query,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mul_assoc,←Finset.mul_sum]
  field_simp

theorem query_is_transform (C : X w→Bool) (even : Even w) (x : X w) :
    dht (fun v=>(walsh C v:ℝ)) x=(query C x:ℝ) := by
  have invR : (∑v,(walsh C v:ℝ)*(phase (dot x v):ℝ))=(2:ℝ)^w*(indicator C x:ℝ) := by
    exact_mod_cast inverse_sum C x
  rw [dht,invR,root_even w even,query,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  have split_w : w=w/2+w/2 := by obtain ⟨m,hm⟩:=even;omega
  conv_lhs => lhs;lhs;rw [split_w,pow_add]
  field_simp

theorem walsh_bound (C : X w→Bool) (v : X w) : |walsh C v|≤(2:ℤ)^w := by
  rw [raw,FastWalsh.coefficient]
  calc
    _≤∑x,|indicator C x*phase (dot v x)| := Finset.abs_sum_le_sum_abs _ _
    _≤∑_x:X w,(1:ℤ) := Finset.sum_le_sum (fun x _=>by
      unfold indicator phase;split <;> split <;> norm_num)
    _=_ := by simp

theorem query_bound (C : X w→Bool) (x : X w) : |query C x|≤(2:ℤ)^(w/2) := by
  unfold query indicator
  cases C x <;> simp

end Paper7.NormalBarrier.SparseWalshCI
#print axioms Paper7.NormalBarrier.SparseWalshCI.query_is_transform
#print axioms Paper7.NormalBarrier.SparseWalshCI.transform_query
#print axioms Paper7.NormalBarrier.SparseWalshCI.support_card
#print axioms Paper7.NormalBarrier.SparseWalshCI.walsh_bound
