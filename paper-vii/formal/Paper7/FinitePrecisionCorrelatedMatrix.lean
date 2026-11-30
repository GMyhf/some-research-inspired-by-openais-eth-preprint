import Paper7.FinitePrecisionCorrelatedSchedule
import Mathlib.LinearAlgebra.Matrix.Rank

/-! A shared characteristic-zero rank bound. Each column may use its own
program and its own finite legal set, provided the selected complete
submatrix uses one sender map and consists entirely of legal pairs. -/

namespace Paper7.CorrelatedDegree

open TruncatedProbeMenu NativeCauchy MvPolynomial PromisePrecision

variable {I S J : Type} [Fintype I] [Fintype S] [Fintype J]

theorem rational_rank (raw : I→S→Base) (D : ℕ) (M : Matrix S J ℚ)
    (hM : ∀j,∃Q : MvPolynomial I ℚ,Q.totalDegree ≤ D ∧
      ∀s,eval (fun i=>rationalMap (raw i s)) Q=M s j) :
    M.rank ≤ (D+Fintype.card I).choose (Fintype.card I) := by
  have hspan : Submodule.span ℚ (Set.range M.col) ≤ rationalSpace raw D := by
    apply Submodule.span_le.mpr
    rintro v ⟨j,rfl⟩
    obtain ⟨Q,hQ,eQ⟩ := hM j
    refine ⟨Q,?_,funext eQ⟩
    change Q∈restrictTotalDegree I ℚ D
    simpa only [mem_restrictTotalDegree] using hQ
  calc
    M.rank=Module.finrank ℚ (Submodule.span ℚ (Set.range M.col)) := Matrix.rank_eq_finrank_span_cols M
    _ ≤ Module.finrank ℚ (rationalSpace raw D) := Submodule.finrank_mono hspan
    _ ≤ (D+Fintype.card I).choose (Fintype.card I) :=
      (Submodule.finrank_map_le (evaluate raw) (restrictTotalDegree I ℚ D)).trans_eq
        (CapacityPatterns.finrank_restrictTotalDegree ℚ I D)

theorem program_matrix (raw : I→S→ℤ) (L : List ℕ) (p : ℕ)
    (F : Matrix S J (FinitePrecision.Word p)) (hF : ∀j,Program raw L p (fun s=>F s j)) :
    ∃M : Matrix S J Base,(∀s j,reduce p (M s j)=F s j) ∧
      Matrix.rank (fun s j=>rationalMap (M s j)) ≤
        (degree (Fintype.card I) (p+L.sum) L.length+Fintype.card I).choose (Fintype.card I) := by
  choose v Q hQ eQ ev using fun j=>program_polynomial raw L p (fun s=>F s j) (hF j)
  refine ⟨fun s j=>v j s,fun s j=>ev j s,?_⟩
  apply rational_rank (fun i s=>(raw i s : Base))
  intro j
  refine ⟨Q j,hQ j,fun s=>?_⟩
  simpa only [map_intCast] using eQ j s

theorem column_domains {T : J→Type} [∀j,Fintype (T j)]
    (raw : I→S→ℤ) (supplied : ∀j,I→T j→ℤ) (legal : ∀j,S→T j)
    (same_sender : ∀j s i,supplied j i (legal j s)=raw i s)
    (L : List ℕ) (p : ℕ) (F : ∀j,T j→FinitePrecision.Word p)
    (hF : ∀j,Program (supplied j) L p (F j)) :
    ∃M : Matrix S J Base,(∀s j,reduce p (M s j)=F j (legal j s)) ∧
      Matrix.rank (fun s j=>rationalMap (M s j)) ≤
        (degree (Fintype.card I) (p+L.sum) L.length+Fintype.card I).choose (Fintype.card I) := by
  choose v Q hQ eQ ev using fun j=>program_polynomial (supplied j) L p (F j) (hF j)
  refine ⟨fun s j=>v j (legal j s),fun s j=>ev j (legal j s),?_⟩
  apply rational_rank (fun i s=>(raw i s : Base))
  intro j
  refine ⟨Q j,hQ j,fun s=>?_⟩
  simpa only [same_sender,map_intCast] using eQ j (legal j s)

#print axioms program_matrix
#print axioms column_domains

end Paper7.CorrelatedDegree
