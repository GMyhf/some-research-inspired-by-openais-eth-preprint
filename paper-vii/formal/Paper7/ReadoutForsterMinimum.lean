import Paper7.ReadoutForsterGram
import Paper7.ReadoutForsterDiameter
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

/-! A determinant on the zero-mean log-weight hyperplane attains its
global minimum. All r-row minors are nonzero, so every determinant
sublevel lies inside an explicit finite box. -/

noncomputable section
namespace Paper7.ReadoutForster
open scoped BigOperators Matrix
variable {I:Type*} [Fintype I] [DecidableEq I] [Nonempty I] {r:ℕ}

def potential (U:I→Fin r→ℝ) (t:I→ℝ) := (gram U (fun i => Real.exp (t i))).det

omit [DecidableEq I] [Nonempty I] in
theorem potential_continuous (U:I→Fin r→ℝ) : Continuous (potential U) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [gram,Matrix.sum_apply,rowTerm,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
  fun_prop

omit [DecidableEq I] [Nonempty I] in
theorem all_minors (U:I→Fin r→ℝ) (spark:FullSpark U) (rn:r≤Fintype.card I) :
    ∃d:ℝ,0<d ∧ ∀s:Fin r↪I,d≤(submatrix U s).det^2 := by
  classical
  letI : Nonempty (Fin r↪I) := Function.Embedding.nonempty_of_card_le (by simpa using rn)
  let volume (s:Fin r↪I) := (submatrix U s).det^2
  let d := Finset.univ.inf' (Finset.univ_nonempty (α := Fin r↪I)) volume
  refine ⟨d,?_,fun s => Finset.inf'_le volume (Finset.mem_univ s)⟩
  dsimp [d]; rw [Finset.lt_inf'_iff]
  intro s _; exact sq_pos_of_ne_zero (spark s)

omit [DecidableEq I] [Nonempty I] in
theorem sublevel_subsets (U:I→Fin r→ℝ) (spark:FullSpark U) (d:ℝ) (pos:0<d)
    (low:∀s:Fin r↪I,d≤(submatrix U s).det^2) (t:I→ℝ) (level:potential U t≤potential U 0) :
    SubsetBound t r (potential U 0/d) := by
  intro T size
  let e := (T.equivFinOfCardEq size).symm
  let s := e.toEmbedding.trans (Function.Embedding.subtype (·∈T))
  have sums : (∑j,t (s j))=∑i∈T,t i := by
    rw [←Finset.sum_coe_sort T t]
    exact Equiv.sum_comp e (fun i:T => t i.val)
  have term := (minor_gram U (fun i => Real.exp (t i)) s (fun i => Real.exp_pos _) spark).2
  rw [←Real.exp_sum, sums] at term
  have bound := (mul_le_mul_of_nonneg_right (low s) (Real.exp_pos (∑i∈T,t i)).le).trans (term.trans level)
  exact (le_div_iff₀ pos).mpr ((mul_le_mul_of_nonneg_right ((le_of_lt (lt_add_one _)).trans
    (Real.add_one_le_exp (∑i∈T,t i))) pos.le).trans (by simpa only [mul_comm] using bound))

theorem choose_minimum (U:I→Fin r→ℝ) (spark:FullSpark U) (hr:0<r) (rn:r<Fintype.card I) :
    ∃t:I→ℝ,(∑i,t i)=0 ∧ ∀x:I→ℝ,(∑i,x i)=0→potential U t≤potential U x := by
  classical
  obtain ⟨d,pos,low⟩ := all_minors U spark rn.le
  obtain ⟨s⟩ : Nonempty (Fin r↪I) := Function.Embedding.nonempty_of_card_le (by simpa using rn.le)
  have phiPos : 0<potential U 0 :=
    (minor_gram U (fun i => Real.exp ((0:I→ℝ) i)) s (fun i => Real.exp_pos _) spark).1.det_pos
  let L := potential U 0/d
  let B := (Fintype.card (Equiv.Perm I):ℝ)*L
  have hL : 0≤L := (div_pos phiPos pos).le
  have hB : 0≤B := by dsimp [B]; positivity
  let box := Set.Icc (fun _:I => -B) (fun _ => B)
  let zero := {x:I→ℝ | (∑i,x i)=0}
  have cz : IsClosed zero := isClosed_eq (by fun_prop) continuous_const
  have compact : IsCompact (box∩zero) := isCompact_Icc.inter_right cz
  have origin : (0:I→ℝ)∈box∩zero := ⟨⟨fun _ => neg_nonpos.mpr hB,fun _ => hB⟩,by simp [zero]⟩
  obtain ⟨t,place,minimum⟩ := compact.exists_isMinOn ⟨0,origin⟩ (potential_continuous U).continuousOn
  refine ⟨t,place.2,?_⟩
  intro x hx
  by_cases cost:potential U x≤potential U 0
  · have bound := bounded_coordinates x hx hr rn hL (sublevel_subsets U spark d pos low x cost)
    exact minimum ⟨⟨fun i => (abs_le.mp (bound i)).1,fun i => (abs_le.mp (bound i)).2⟩,hx⟩
  · exact (minimum origin).trans (le_of_not_ge cost)

end Paper7.ReadoutForster

#print axioms Paper7.ReadoutForster.choose_minimum
