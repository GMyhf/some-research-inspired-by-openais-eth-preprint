import Paper7.NormalBarrierTraceCounts

/-! Integer Walsh inversion indexed by the full binary algebraic dual.
No Fourier representation or supplied coefficient list is assumed. -/
noncomputable section
namespace Paper7.NormalBarrier.TraceSlices
open QuadraticVerifier Finset LinearMap
open scoped BigOperators Classical
variable {A:Type} [AddCommGroup A] [Module F A] [Fintype A] {w:ℕ}

theorem phase_product (a b:F) : phase (a+b)=phase a*phase b := by decide +revert
theorem phase_neg (z:F) (h:z≠0) : phase z= -1 := by simp [phase,h]
theorem phase_zero : phase (0:F)=1 := rfl

theorem total_phase (f:Module.Dual F A) :
    (∑a:A,phase (f a))=if f=0 then (Fintype.card A:ℤ) else 0 := by
  by_cases hz:f=0
  · simp [hz,phase]
  · have ex:∃a,f a≠0:=by
      by_contra! all;exact hz (LinearMap.ext all)
    obtain ⟨d,off⟩:=ex
    have translate:=Equiv.sum_comp (Equiv.addRight d) (fun a:A=>phase (f a))
    have moved:(∑a:A,phase (f (a+d)))=∑a,phase (f a):=translate
    simp only [map_add,phase_product,phase_neg _ off,mul_neg_one,Finset.sum_neg_distrib] at moved
    rw [if_neg hz];omega

def walshCoeff (C:X w→Bool) (f:Form w) : ℤ := ∑x:X w,(if C x then 1 else 0)*phase (f x)
def spectrum (C:X w→Bool) := univ.filter (fun f:Form w=>walshCoeff C f≠0)

theorem kernel_orthogonal (x y:X w) :
    (∑f:Form w,phase (f x)*phase (f y))=if x=y then (2:ℤ)^w else 0 := by
  let t:=Module.Dual.eval F (X w) (x+y)
  have point (f:Form w) : phase (f x)*phase (f y)=phase (t f) :=by
    change _=phase (f (x+y));rw [map_add,phase_product]
  simp only [point,total_phase,form_card,Nat.cast_pow,Nat.cast_ofNat]
  have iff : t=0 ↔ x=y := by
    constructor
    · intro zero
      have eq:x+y=0:=Module.eval_apply_injective F (by rw [map_zero];exact zero)
      funext i;exact CharTwo.add_eq_zero.mp (congrFun eq i)
    · intro eq;subst y
      have vector:x+x=0:=funext (fun i=>CharTwo.add_self_eq_zero (x i))
      rw [show t=Module.Dual.eval F (X w) (x+x) from rfl,vector,map_zero]
  simp [iff]

theorem inversion (C:X w→Bool) (y:X w) :
    (∑f:Form w,walshCoeff C f*phase (f y))=(2:ℤ)^w*(if C y then 1 else 0) := by
  simp only [walshCoeff,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum,kernel_orthogonal,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  cases C y <;> simp

theorem supported_inversion (C:X w→Bool) (y:X w) :
    (∑f∈spectrum C,walshCoeff C f*phase (f y))=(2:ℤ)^w*(if C y then 1 else 0) := by
  rw [←inversion]
  apply Finset.sum_subset (filter_subset ..)
  intro f _ miss;have v:walshCoeff C f=0:=by simpa [spectrum] using miss
  simp [v]

theorem zero_frequency (C:X w→Bool) : walshCoeff C 0=(accepted C:ℤ) := by
  simp only [walshCoeff,zero_apply,phase_zero,mul_one,accepted,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

end Paper7.NormalBarrier.TraceSlices
#print axioms Paper7.NormalBarrier.TraceSlices.supported_inversion
