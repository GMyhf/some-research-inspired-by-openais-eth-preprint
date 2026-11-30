import Paper7.NormalBarrierWalshInversion
import Paper7.NormalBarrierTraceMajority

/-! The same streaming count works under the weaker promise of a
sparse integer Walsh spectrum. The frequencies are used in the proof
only, and are never passed to the querying routine. -/
noncomputable section
namespace Paper7.NormalBarrier.TraceSlices
open QuadraticVerifier LinearMap Finset
open scoped BigOperators Classical
variable (K:Type) [Field K] [Fintype K] [Algebra F K] {w:ℕ}

def collisions (C:X w→Bool) : Finset K := ((spectrum C).erase 0).biUnion (roots K)

theorem collisions_bound (C:X w→Bool) (hw:0<w) :
    (collisions K C).card≤(spectrum C).card*(w-1) := by
  apply Finset.card_biUnion_le.trans
  calc
    _≤∑_f∈(spectrum C).erase 0,(w-1) := sum_le_sum fun f hf=>root_bound K (ne_of_mem_erase hf) hw
    _≤_:=by simp only [sum_const,nsmul_eq_mul];exact Nat.mul_le_mul_right _ (card_erase_le ..)

theorem trace_character (f:Form w) (b:K) (outside:b∉roots K f) :
    (∑a:K,phase (f (probe K b a)))=0 := by
  have nz:(polynomial K f).eval b≠0:=by simpa [roots] using outside
  have nonzero:f.comp (probe K b)≠0:=by
    intro zero
    haveI : FiniteDimensional F K := Module.Finite.of_finite
    apply nz;apply traceForm_nondegenerate F K
    intro a;rw [Algebra.traceForm_apply,mul_comm,←probed_form]
    exact DFunLike.congr_fun zero a
  exact (total_phase (f.comp (probe K b))).trans (if_neg nonzero)

theorem sparse_ratio (C:X w→Bool) (b:K) (good:b∉collisions K C) :
    sliceCount K C b*2^w=Fintype.card K*accepted C := by
  have every (f:Form w) (hf:f∈spectrum C) : (∑a:K,phase (f (probe K b a)))=if f=0 then (Fintype.card K:ℤ) else 0 := by
    by_cases z:f=0
    · simp [z,phase]
    · rw [if_neg z];apply trace_character
      exact fun member=>good (mem_biUnion.mpr ⟨f,mem_erase.mpr ⟨z,hf⟩,member⟩)
  have sum: (∑a:K,∑f∈spectrum C,walshCoeff C f*phase (f (probe K b a)))=(2:ℤ)^w*(sliceCount K C b:ℤ) := by
    simp only [supported_inversion,sliceCount,accepted,Nat.cast_sum,Finset.mul_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,Function.comp_apply]
  rw [Finset.sum_comm] at sum
  have eqs:(∑f∈spectrum C,∑a:K,walshCoeff C f*phase (f (probe K b a)))=
      (accepted C:ℤ)*Fintype.card K := by
    calc
      _=∑f∈spectrum C,walshCoeff C f*(if f=0 then (Fintype.card K:ℤ) else 0) := by
        apply sum_congr rfl;intro f hf;rw [←Finset.mul_sum,every f hf]
      _=_:=by
        simp only [mul_ite,mul_zero,Finset.sum_ite_eq',zero_frequency]
        by_cases h:0∈spectrum C
        · simp [h]
        · have z:walshCoeff C 0=0:=by simpa [spectrum] using h
          simp [h,←zero_frequency,z]
  rw [eqs] at sum
  exact_mod_cast (show (sliceCount K C b:ℤ)*2^w=(Fintype.card K:ℤ)*(accepted C:ℤ) by linarith only [sum])

variable (order:Fin (Fintype.card K)≃K)
theorem sparse_exact (C:X w→Bool) (hw:0<w) (s:ℕ) (sparse:(spectrum C).card≤s)
    (field:2*(s*(w-1))<Fintype.card K) : result K order C=accepted C := by
  have small:2*(collisions K C).card<Fintype.card K:=
    (Nat.mul_le_mul_left 2 ((collisions_bound K C hw).trans (Nat.mul_le_mul_right _ sparse))).trans_lt field
  obtain ⟨b,_,good⟩:=exists_mem_notMem_of_card_lt_card (t:=univ) (s:=collisions K C) (by rw [card_univ];omega)
  have rate:=sparse_ratio K C b good
  have chosen:voted K order C=sliceCount K C b:=by
    apply majority_rule K order _ (collisions K C) small
    intro z hz;rw [read_eq]
    exact Nat.eq_of_mul_eq_mul_right (show 0<2^w by positivity) ((sparse_ratio K C z hz).trans rate.symm)
  rw [result,chosen,rate,Nat.mul_div_cancel_left _ Fintype.card_pos]

end Paper7.NormalBarrier.TraceSlices
#print axioms Paper7.NormalBarrier.TraceSlices.sparse_exact
