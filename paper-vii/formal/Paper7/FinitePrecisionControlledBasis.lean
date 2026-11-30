import Paper7.FinitePrecisionControlledDegree

/-! One common lattice is selected for an entire charged phase. All
typed registers and all following bounded-control operations use it. -/

namespace Paper7.CorrelatedDegree

open MvPolynomial TruncatedProbeMenu NativeCauchy PromisePrecision FinitePrecision
open scoped BigOperators

def controlledDegree (h P c : ℕ) : ℕ→ℕ
  | 0=>blockDegree h P c
  | d+1=>controlledDegree h P c d*
      blockDegree ((controlledDegree h P c d+h).choose h) P c

theorem blockDegree_mono {r s q P c : ℕ} (hr : r≤s) (hq : q≤P) :
    blockDegree r q c ≤ blockDegree s P c :=
  Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul hr hq)) hr)
    (Nat.mul_le_mul_left _ hq)

variable {I S : Type} [Fintype I] [Fintype S] (raw : I→S→Base)

noncomputable def stageVars (P c : ℕ) : List ℕ→Type
  | []=>I
  | _::L=>Fin (basisSize raw (controlledDegree (Fintype.card I) P c L.length))

noncomputable instance stageFintype (P c : ℕ) (L : List ℕ) : Fintype (stageVars raw P c L) := by
  cases L <;> unfold stageVars <;> infer_instance

noncomputable def stageRaw (P c : ℕ) : (L : List ℕ)→stageVars raw P c L→S→Base
  | []=>raw
  | _::L=>generator raw (controlledDegree (Fintype.card I) P c L.length)

theorem stage_degree (P c : ℕ) (L : List ℕ) (q : ℕ) (hq : q≤P) {f : S→Word q}
    (hf : Cellwise (stageRaw raw P c L) c q f) :
    ∃v∈integralSpace raw (controlledDegree (Fintype.card I) P c L.length),
      ∀s,reduce q (v s)=f s := by
  by_cases z : q=0
  · subst q
    refine ⟨0,(integralSpace raw _).zero_mem,fun s=>?_⟩
    change (reduce 0 (0:Base) : ZMod 1)=(f s : ZMod 1)
    exact Subsingleton.elim (α:=ZMod 1) _ _
  have pos : 0<q := Nat.pos_of_ne_zero z
  obtain ⟨v,hv,ev⟩ := cellwise_degree (stageRaw raw P c L) c q pos hf
  cases L with
  | nil=>
    refine ⟨v,integral_mono raw ?_ hv,ev⟩
    exact blockDegree_mono le_rfl hq
  | cons a L=>
    let D:=controlledDegree (Fintype.card I) P c L.length
    have hg (j : Fin (basisSize raw D)) : generator raw D j∈integralSpace raw D :=
      (commonBasis raw D j).property
    have h := substitute_integral raw (generator raw D) D
      (blockDegree (basisSize raw D) q c) hg (by simpa only [stageRaw,stageVars,Fintype.card_fin] using hv)
    refine ⟨v,integral_mono raw ?_ h,ev⟩
    change D*blockDegree (basisSize raw D) q c ≤ D*blockDegree ((D+Fintype.card I).choose (Fintype.card I)) P c
    exact Nat.mul_le_mul_left D (blockDegree_mono (common_rank raw D) hq)

omit [Fintype I] in
theorem lattice_cellwise (D c q : ℕ) {v : S→Base} {f : S→Word q}
    (hv : v∈integralSpace raw D) (ev : ∀s,reduce q (v s)=f s) :
    Cellwise (generator raw D) c q f := by
  classical
  obtain ⟨a,ha⟩ := common_span raw D v hv
  apply Cellwise.polynomial (∑j,C (a j)*X j)
  intro s
  have e : eval (fun j=>generator raw D j s) (∑j,C (a j)*X j)=v s := by
    simp only [map_sum,map_mul,eval_C,eval_X]
    exact (ha s).symm
  rw [e,ev]

omit [Fintype I] [Fintype S] in
theorem integral_divide (D a : ℕ) {u : S→Base} (hu : u∈integralSpace raw D)
    (legal : ∀s,(2:Base)^a∣u s) :
    ∃v∈integralSpace raw D,∀s,u s=(2:Base)^a*v s := by
  choose v ev using legal
  obtain ⟨Q,hQ,eQ⟩ := (integral_mem raw D u).mp hu
  refine ⟨v,(integral_mem raw D v).mpr ⟨C ((2:ℚ)^a)⁻¹*Q,?_,?_⟩,ev⟩
  · exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C,zero_add] using hQ)
  · intro s
    rw [map_mul,eval_C,eQ,ev,map_mul,map_pow,map_ofNat]
    exact inv_mul_cancel_left₀ (by positivity) _

#print axioms stage_degree
#print axioms integral_divide

end Paper7.CorrelatedDegree
