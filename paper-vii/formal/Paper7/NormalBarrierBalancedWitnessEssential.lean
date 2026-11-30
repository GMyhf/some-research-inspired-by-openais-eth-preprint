import Paper7.NormalBarrierBalancedWitnessPadded

/-! Every projected coordinate can be made essential in the padded
witness-list example. The basis vectors are all taken outside the actual
period subspace. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessSparse
open QuadraticVerifier TraceSlices Module WitnessSampling
open scoped BigOperators Classical

theorem outside_basis (P : Submodule F (X w)) (proper : P≠⊤) :
    ∃ U : X w ≃ₗ[F] X w, ∀ i, U (Pi.basisFun F (Fin w) i) ∉ P := by
  have outside : ∃ t : X w, t∉P := by
    by_contra! all
    exact proper (top_unique (fun x _ => all x))
  obtain ⟨t,ht⟩ := outside
  let sc : {x : X w // x∉P} → X w := Subtype.val
  have whole : Submodule.span F (Set.range sc)=⊤ := by
    apply top_unique
    intro x _
    have entry (y : X w) (h : y∉P) : y∈Submodule.span F (Set.range sc) :=
      Submodule.subset_span ⟨⟨y,h⟩,rfl⟩
    by_cases hx : x∈P
    · have away : x+t∉P := by
        intro bad
        exact ht (by simpa using P.sub_mem bad hx)
      simpa using (Submodule.span F (Set.range sc)).sub_mem (entry (x+t) away) (entry t ht)
    · exact entry x hx
  obtain ⟨κ,a,inj,span,li⟩ := exists_linearIndependent' F sc
  letI : Fintype κ := Fintype.ofInjective (fun i => (a i).val) (Subtype.val_injective.comp inj)
  let b := Basis.mk li ((span.trans whole).ge)
  have card : Fintype.card κ = w := by simpa only [X,Module.finrank_fin_fun] using (Module.finrank_eq_card_basis b).symm
  let e := Fintype.equivFinOfCardEq card
  let b' := b.reindex e
  refine ⟨b'.equivFun.symm,?_⟩
  intro i
  have eq : b'.equivFun.symm (Pi.basisFun F (Fin w) i)=b' i := by
    apply b'.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    ext j
    rw [b'.equivFun_self,Pi.basisFun_apply,Pi.single_apply]
    simp [eq_comm]
  rw [eq,show b' i=b (e.symm i) from b.reindex_apply e i,Basis.mk_apply]
  exact (a (e.symm i)).property

theorem essential (C : X w → Bool) (accepts : ∃ x, C x=true) (rejects : ∃ x, C x=false) :
    ∃ U : X w ≃ₗ[F] X w, ∀ i, ∃ z, C (U (z+Pi.basisFun F (Fin w) i)) ≠ C (U z) := by
  have proper : periods C≠⊤ := by
    intro eq
    obtain ⟨x,hx⟩ := accepts
    obtain ⟨y,hy⟩ := rejects
    have h := (true_period C (y-x)).mp (eq ▸ Submodule.mem_top) x
    rw [add_sub_cancel,hy,hx] at h
    contradiction
  obtain ⟨U,all⟩ := outside_basis (periods C) proper
  refine ⟨U,?_⟩
  intro i
  have h := (true_period C (U (Pi.basisFun F (Fin w) i))).not.mp (all i)
  push_neg at h
  obtain ⟨x,hx⟩ := h
  exact ⟨U.symm x,by simpa only [map_add,LinearEquiv.apply_symm_apply] using hx⟩

theorem size_strict (w : ℕ) (hw : 256≤w) : 2*w^3 < 2^w := by
  induction w, hw using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have four : 4≤n := by omega
    have step : (n+1)^3 ≤ 2*n^3 := by
      nlinarith only [Nat.mul_le_mul_right (n*n) four,Nat.mul_le_mul_right n four,hn]
    calc
      2*(n+1)^3 ≤ 2*(2*n^3) := Nat.mul_le_mul_left _ step
      _ < 2*2^n := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2^(n+1) := (pow_succ' ..).symm

def listVal (W : Finset (Finset (Fin w))) (x : X w) : Bool :=
  decide ((WitnessSampling.coordinates w).symm x∈W)

theorem essential_padded (w : ℕ) (hw : 256≤w) (W : Finset (Finset (Fin w)))
    (ne : W.Nonempty) (size : W.card≤2*w^3) :
    ∃ U : X w ≃ₗ[F] X w, ∀ i, ∃ z, let e := Pi.basisFun F (Fin w) i
      (raw W (U (z+e),U 0) ≠ raw W (U z,U 0)) ∧
      (raw W (U 0,U (z+e)) ≠ raw W (U 0,U z)) := by
  obtain ⟨t,ht⟩ := ne
  have non : W ≠ Finset.univ := by
    intro eq
    have cr : W.card < 2^w := size.trans_lt (size_strict w hw)
    simp [eq] at cr
  have omitOne : ∃ t : Finset (Fin w), t∉W := by
    by_contra! full
    exact non (Finset.eq_univ_of_forall full)
  obtain ⟨q,hq⟩ := omitOne
  obtain ⟨U,all⟩ := essential (listVal W)
    ⟨WitnessSampling.coordinates w t,by simp [listVal,ht]⟩ ⟨WitnessSampling.coordinates w q,by simp [listVal,hq]⟩
  refine ⟨U,?_⟩
  intro i
  obtain ⟨z,changes⟩ := all i
  exact ⟨z,by simpa [raw,listVal] using changes,by simpa [raw,listVal] using changes⟩

end Paper7.NormalBarrier.WitnessSparse

#print axioms Paper7.NormalBarrier.WitnessSparse.outside_basis
#print axioms Paper7.NormalBarrier.WitnessSparse.essential_padded
