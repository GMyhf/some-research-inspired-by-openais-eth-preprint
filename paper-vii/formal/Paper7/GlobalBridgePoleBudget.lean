import Paper7.GlobalBridgePrograms

/-! A uniform finite bound on each original rational gate parameter gives
one topology with an exact 2-adic realization in that same ball and an
exact realization over the algebraic numbers. Any finite vector of
separate pole budgets is dominated by its maximum. -/
noncomputable section
namespace Paper7.GlobalBridge.PoleBudget
open NativeTopology BalancedFactors SharedCircuit MvPolynomial NativeCompact
open scoped Classical

theorem number_descent {I J : Type} [Fintype I] {F : Type} [Field F] [Algebra ℚ F]
    (P : J → MvPolynomial I ℚ) (z : J → ℚ) (x : I→F) (h : ∀j,aeval x (P j)=algebraMap ℚ F (z j)) :
    ∃t : I→AlgebraicClosure ℚ,∀j,aeval t (P j)=(z j:AlgebraicClosure ℚ) := by
  let G := fun j => P j-C (z j)
  let M : Ideal (MvPolynomial I ℚ) := Ideal.span (Set.range G)
  have cap : M≤RingHom.ker (aeval x : MvPolynomial I ℚ →ₐ[ℚ] F).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change aeval x (P j-C (z j))=0
    simp [h]
  have proper : M≠⊤ := by
    intro he
    have h1 := cap (show 1∈M by rw [he]; trivial)
    change (aeval x) 1=0 at h1
    rw [map_one] at h1
    exact one_ne_zero h1
  obtain ⟨L,hl,hL⟩ := Ideal.exists_le_maximal M proper
  obtain ⟨t,ht⟩ := eq_vanishingIdeal_singleton_of_isMaximal (AlgebraicClosure ℚ) hl
  refine ⟨t,fun j => ?_⟩
  have member := hL (Ideal.subset_span (Set.mem_range_self j) : G j∈M)
  rw [ht] at member
  have hh := (mem_vanishingIdeal_singleton_iff t (G j)).mp member
  simpa [G,sub_eq_zero] using hh

private theorem eval_rat {I K : Type} [Field K] [CharZero K]
    (t : I → ℚ) (P : MvPolynomial I ℚ) :
    aeval (fun i => (t i:K)) P=((aeval t P:ℚ):K) := by
  change _=(algebraMap ℚ K) (aeval t P)
  rw [map_aeval]
  rfl

theorem circuit {J:Type} (m T B:ℕ) (u:J→Fin m→₀ℕ) (z:J→ℚ) (supply:Approximates m T B u z):
    ∃n≤T,∃g:Shape m n,∃x:Slot n→ℚ_[2],∃y:Slot n→AlgebraicClosure ℚ,
      (∀i,‖x i‖≤(2:ℝ)^B) ∧
      (∀j,coeff (u j) (bareOutput (instantiate g x).1 (instantiate g x).2)=(z j:ℚ_[2])) ∧
      (∀j,coeff (u j) (bareOutput (instantiate g y).1 (instantiate g y).2)=(z j:AlgebraicClosure ℚ)) := by
  classical
  let good (g : Shapes m T) (p : ℕ) := ∃x : Slot g.1.val → ℚ_[2], (∀i,‖x i‖≤(2:ℝ)^B) ∧
    ∀j,‖aeval x (parameter g.2 (u j))-(z j:ℚ_[2])‖ ≤ (1/2:ℝ)^p
  have lower (g : Shapes m T) (p q : ℕ) (hpq : p≤q) (hh : good g q) : good g p := by
    obtain ⟨x,hx,hr⟩ := hh
    exact ⟨x,hx,fun j => (hr j).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hpq)⟩
  have coarse (p : ℕ) : ∃g,good g p := by
    obtain ⟨q,hpq,n,hn,P,out,hb,he⟩ := supply p
    let g : Shapes m T := ⟨⟨n,by omega⟩,shapeOf P out⟩
    let t := paramsOf P out
    refine ⟨g,lower g p q hpq ⟨(fun i => (t i:ℚ_[2])),fun i => bounded_norm B (hb i),?_⟩⟩
    intro j
    rw [eval_rat,parameter_eval]
    have hr : polynomial g.2 t=bareOutput P out := freeze P out X C
    rw [hr]
    exact norm_congruent (he j)
  obtain ⟨g,hg⟩ := fixed_topology good lower coarse
  obtain ⟨x,hx,h⟩:=compact_limit (fun j=>parameter g.2 (u j)) z ((2:ℝ)^B) hg
  obtain ⟨y,hy⟩:=number_descent (fun j=>parameter g.2 (u j)) z x h
  refine ⟨g.1.val,by have:=g.1.isLt;omega,g.2,x,y,hx,?_,?_⟩
  · intro j
    have eq:bareOutput (instantiate g.2 x).1 (instantiate g.2 x).2=polynomial g.2 x:=instantiate_run _ _ X C
    rw [eq,←parameter_eval];exact h j
  · intro j
    have eq:bareOutput (instantiate g.2 y).1 (instantiate g.2 y).2=polynomial g.2 y:=instantiate_run _ _ X C
    rw [eq,←parameter_eval];exact hy j
end Paper7.GlobalBridge.PoleBudget
#print axioms Paper7.GlobalBridge.PoleBudget.circuit
