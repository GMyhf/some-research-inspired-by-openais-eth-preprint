import Paper7.FinitePrecisionCorrelatedPhases

/-! N9: the complete depth-dependent degree recurrence for all actual
typed finite-word programs on a finite correlated sender domain. -/

namespace Paper7.CorrelatedDegree

open TruncatedProbeMenu NativeCauchy MvPolynomial PromisePrecision

variable {I S : Type} [Fintype I] [Fintype S]

def degree (h P : ℕ) : ℕ→ℕ
  | 0=>h+2*P
  | d+1=>degree h P d*((degree h P d+h).choose h+2*P)

omit [Fintype S] in
theorem ordinary_degree (raw : I→S→Base) (q : ℕ) {v : S→Base}
    (hv : v∈Algebra.adjoin Base (Set.range raw)) :
    ∃u∈integralSpace raw (Fintype.card I+2*q-2),∀s,reduce q (u s)=reduce q (v s) := by
  classical
  have hp : v∈(MvPolynomial.aeval (R:=Base) raw).range := by
    simpa only [Algebra.adjoin_range_eq_range_aeval] using hv
  obtain ⟨P,hP⟩ := hp
  obtain ⟨L,hL,eL⟩ := integral_degree q P
  let u : S→Base := fun s=>eval (fun i=>raw i s) L
  refine ⟨u,(integral_mem raw _ u).mpr ⟨L.map rationalMap,?_,?_⟩,?_⟩
  · exact (Finset.sup_mono (MvPolynomial.support_map_subset rationalMap L)).trans hL
  · intro s
    exact (mapped_eval rationalMap L (fun i=>raw i s)).symm
  · intro s
    exact (eL (fun i=>raw i s)).trans
      (congrArg (reduce q) ((aeval_point raw P s).symm.trans (congrFun hP s)))

theorem order_degree (raw : I→S→ℤ) (L : List ℕ) (P : ℕ) :
    ∀q,q+L.sum ≤ P→∀v∈scheduleOrder raw L,
      ∃u∈integralSpace (fun i s=>(raw i s : Base)) (degree (Fintype.card I) P L.length),
        ∀s,reduce q (u s)=reduce q (v s) := by
  induction L with
  | nil=>
    intro q hq v hv
    obtain ⟨u,hu,eu⟩ := ordinary_degree (fun i s=>(raw i s : Base)) q hv
    refine ⟨u,integral_mono _ ?_ hu,eu⟩
    simp only [List.sum_nil,Nat.add_zero] at hq
    simp only [List.length_nil,degree]
    omega
  | cons a L ih=>
    intro q hq v hv
    have hqa : q+a+L.sum ≤ P := by simpa only [List.sum_cons,Nat.add_assoc] using hq
    obtain ⟨u,hu,eu⟩ := phase_degree (fun i s=>(raw i s : Base))
      (degree (Fintype.card I) P L.length) q a (scheduleOrder raw L) (ih (q+a) hqa) hv
    refine ⟨u,integral_mono _ ?_ hu,eu⟩
    simp only [List.length_cons,degree]
    apply Nat.mul_le_mul_left
    have hr := common_rank (fun i s=>(raw i s : Base)) (degree (Fintype.card I) P L.length)
    omega

theorem program_polynomial (raw : I→S→ℤ) (L : List ℕ) (p : ℕ)
    (f : S→FinitePrecision.Word p) (hf : Program raw L p f) :
    ∃v : S→Base,∃Q : MvPolynomial I ℚ,
      Q.totalDegree ≤ degree (Fintype.card I) (p+L.sum) L.length ∧
      (∀s,eval (fun i=>(raw i s : ℚ)) Q=rationalMap (v s)) ∧
      (∀s,reduce p (v s)=f s) := by
  obtain ⟨u,hu,eu⟩ := program_sound hf
  obtain ⟨v,hv,ev⟩ := order_degree raw L (p+L.sum) p le_rfl u hu
  obtain ⟨Q,hQ,eQ⟩ := (integral_mem _ _ v).mp hv
  refine ⟨v,Q,hQ,?_,fun s=>(ev s).trans (eu s)⟩
  intro s
  simpa only [map_intCast] using eQ s

#print axioms ordinary_degree
#print axioms order_degree
#print axioms program_polynomial

end Paper7.CorrelatedDegree
