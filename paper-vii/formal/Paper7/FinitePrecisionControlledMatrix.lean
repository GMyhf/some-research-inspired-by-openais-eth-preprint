import Paper7.FinitePrecisionControlledGrowth
import Paper7.FinitePrecisionCorrelatedMatrix
import IntegralOutputTransfer

/-! The actual finite-message matrix and its full-rank residue obstruction
for the bounded-control program, with all polynomial constants explicit. -/

namespace Paper7.CorrelatedDegree

open TruncatedProbeMenu NativeCauchy MvPolynomial PromisePrecision FinitePrecision

variable {I S J : Type} [Fintype I] [Fintype S] [Fintype J]

theorem controlled_matrix (raw : I→S→ℤ) (c : ℕ) (L : List ℕ) (p : ℕ)
    (F : Matrix S J (Word p)) (hF : ∀j,Controlled raw c L p (fun s=>F s j)) :
    ∃M : Matrix S J Base,(∀s j,reduce p (M s j)=F s j) ∧
      Matrix.rank (fun s j=>rationalMap (M s j)) ≤
        (controlledDegree (Fintype.card I) (max (max p c) 1+L.sum) c L.length+Fintype.card I).choose (Fintype.card I) := by
  choose v Q hQ eQ ev using fun j=>controlled_polynomial raw c L p (fun s=>F s j) (hF j)
  refine ⟨fun s j=>v j s,fun s j=>ev j s,?_⟩
  apply rational_rank (fun i s=>(raw i s : Base))
  intro j
  refine ⟨Q j,hQ j,fun s=>?_⟩
  simpa only [map_intCast] using eQ j s

variable [DecidableEq S]

omit [Fintype J] in
theorem full_residue (raw : I→S→ℤ) (c : ℕ) (L : List ℕ)
    (F : Matrix S S (Word 1)) (det : F.det≠0)
    (hF : ∀j,Controlled raw c L 1 (fun s=>F s j)) :
    Fintype.card S ≤
      (controlledDegree (Fintype.card I) (max (max 1 c) 1+L.sum) c L.length+Fintype.card I).choose (Fintype.card I) := by
  obtain ⟨M,ev,rank⟩ := controlled_matrix raw c L 1 F hF
  have e : (reduce 1).mapMatrix M=F := by ext s j;exact ev s j
  have h := IntegralOutputTransfer.full_rank_of_residue rationalMap (reduce 1)
    rationalMap_injective M F e det
  exact h.symm.trans_le rank

omit [Fintype J] in
theorem full_residue_log (raw : I→S→ℤ) (c : ℕ) (L : List ℕ)
    (F : Matrix S S (Word 1)) (det : F.det≠0) (h : 1≤Fintype.card I)
    (hF : ∀j,Controlled raw c L 1 (fun s=>F s j)) :
    Fintype.card S ≤ 2^((Fintype.card I+1)^(L.length+1)*
      (4+2*c+3*Nat.clog 2 (2+Fintype.card I+(max (max 1 c) 1+L.sum)))) :=
  (full_residue raw c L F det hF).trans (controlled_rank_logarithm _ _ _ _ h)

#print axioms controlled_matrix
#print axioms full_residue_log

end Paper7.CorrelatedDegree
