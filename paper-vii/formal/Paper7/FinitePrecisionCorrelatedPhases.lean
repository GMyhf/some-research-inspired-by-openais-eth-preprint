import Paper7.FinitePrecisionCorrelatedCompose

/-! Congruent integral lifts, legal phase saturation and ordinary algebra
closure on an arbitrary finite correlated promise. -/

namespace Paper7.CorrelatedDegree

open TruncatedProbeMenu NativeCauchy MvPolynomial PromisePrecision

variable {I S : Type}

def approximate (q : ℕ) (A : Subalgebra Base (S→Base)) : Subalgebra Base (S→Base) where
  carrier := {v | ∃u∈A,∀s,reduce q (u s)=reduce q (v s)}
  algebraMap_mem' c := ⟨_,A.algebraMap_mem c,fun _=>rfl⟩
  add_mem' := by
    rintro v z ⟨u,hu,eu⟩ ⟨w,hw,ew⟩
    exact ⟨u+w,A.add_mem hu hw,fun s=>by simp only [Pi.add_apply,map_add,eu,ew]⟩
  mul_mem' := by
    rintro v z ⟨u,hu,eu⟩ ⟨w,hw,ew⟩
    exact ⟨u*w,A.mul_mem hu hw,fun s=>by simp only [Pi.mul_apply,map_mul,eu,ew]⟩

theorem integral_mono (raw : I→S→Base) {D E : ℕ} (h : D≤E) :
    integralSpace raw D ≤ integralSpace raw E := by
  intro v hv
  obtain ⟨P,hP,eP⟩ := (integral_mem raw D v).mp hv
  exact (integral_mem raw E v).mpr ⟨P,hP.trans h,eP⟩

theorem quotient_degree (raw : I→S→Base) (D q a : ℕ) {v g : S→Base}
    (hg : g∈integralSpace raw D)
    (eg : ∀s,reduce (q+a) (g s)=reduce (q+a) (scale a v s)) :
    ∃u∈integralSpace raw D,∀s,reduce q (u s)=reduce q (v s) := by
  have ed (s:S) : (2:Base)^a∣g s := by
    apply (reduce_zero_iff a _).mp
    rw [←reduce_narrow (Nat.le_add_left a q),eg,reduce_narrow]
    exact (reduce_zero_iff a _).mpr (dvd_mul_right _ _)
  choose u eu using ed
  obtain ⟨P,hP,eP⟩ := (integral_mem raw D g).mp hg
  refine ⟨u,(integral_mem raw D u).mpr ⟨C ((2:ℚ)^a)⁻¹*P,?_,?_⟩,?_⟩
  · exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C,zero_add] using hP)
  · intro s
    rw [map_mul,eval_C,eP,eu,map_mul,map_pow,map_ofNat]
    exact inv_mul_cancel_left₀ (by positivity) _
  · intro s
    have e := eg s
    rw [eu] at e
    have e' : reduce (a+q) ((2:Base)^a*u s)=reduce (a+q) ((2:Base)^a*v s) := by
      rw [Nat.add_comm a q]
      exact e
    have h := congrArg (FinitePrecision.publicShift q a) e'
    simpa only [(scaled_word q a (u s)).2,(scaled_word q a (v s)).2] using h

variable [Fintype I] [Fintype S] (raw : I→S→Base)

omit [Fintype I] in
theorem phase_degree (D q a : ℕ) (A : Subalgebra Base (S→Base))
    (hA : ∀v∈A,∃u∈integralSpace raw D,∀s,reduce (q+a) (u s)=reduce (q+a) (v s))
    {v : S→Base} (hv : v∈phaseOrder a A) :
    ∃u∈integralSpace raw (D*(basisSize raw D+2*q-2)),∀s,reduce q (u s)=reduce q (v s) := by
  have hle : phaseOrder a A ≤ approximate q (basisAlgebra raw D) := by
    apply Algebra.adjoin_le
    intro z hz
    obtain ⟨g,hg,eg⟩ := hA (scale a z) hz
    obtain ⟨u,hu,eu⟩ := quotient_degree raw D q a hg eg
    exact ⟨u,lattice_in_algebra raw D hu,eu⟩
  obtain ⟨u,hu,eu⟩ := hle hv
  obtain ⟨z,hz,ez⟩ := basis_degree raw D q hu
  exact ⟨z,hz,fun s=>(ez s).trans (eu s)⟩

#print axioms quotient_degree
#print axioms phase_degree

end Paper7.CorrelatedDegree
