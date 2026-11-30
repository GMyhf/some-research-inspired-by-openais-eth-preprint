import Paper7.ReadoutForsterMinimum
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! At the global minimum, separately tilt each logarithmic row
weight while centering the entire vector. The determinant lemma gives
a scalar derivative and forces all leverage scores to equal r/N. -/

noncomputable section
namespace Paper7.ReadoutForster
open scoped BigOperators Matrix
open Matrix
variable {I:Type*} [Fintype I] [DecidableEq I] {r:ℕ}

omit [DecidableEq I] in
theorem gram_scale (U:I→Fin r→ℝ) (q:I→ℝ) (a:ℝ) :
    gram U (fun j => a*q j)=a • gram U q := by
  simp only [gram,rowTerm,Finset.smul_sum,smul_smul]

theorem gram_edit (U:I→Fin r→ℝ) (q:I→ℝ) (i:I) (a:ℝ) :
    gram U (fun j => q j + if j=i then a else 0)=gram U q+rowTerm (U i) a := by
  ext u v
  simp [gram,rowTerm,Matrix.sum_apply,add_mul,Finset.sum_add_distrib,ite_mul]

def tilt (t:I→ℝ) (i:I) (s:ℝ) (j:I) := t j-s+(if j=i then (Fintype.card I:ℝ)*s else 0)

theorem tilt_mean (t:I→ℝ) (i:I) (s:ℝ) : (∑j,tilt t i s j)=∑j,t j := by
  simp [tilt,Finset.sum_add_distrib,Finset.sum_sub_distrib,nsmul_eq_mul]

theorem tilt_potential (U:I→Fin r→ℝ) (t:I→ℝ) (i:I) (s:ℝ)
    (pos:(gram U (fun j => Real.exp (t j))).PosDef) :
    potential U (tilt t i s)=
      (Real.exp (-(r:ℝ)*s)*(1+(Real.exp ((Fintype.card I:ℝ)*s)-1)*
        (Real.exp (t i)*score (gram U (fun j => Real.exp (t j))) (U i))))*potential U t := by
  let q (j:I) := Real.exp (t j)
  let k := (Real.exp ((Fintype.card I:ℝ)*s)-1)*q i
  have weights : (fun j => Real.exp (tilt t i s j))=
      fun j => Real.exp (-s)*(q j+if j=i then k else 0) := by
    funext j
    by_cases eq:j=i
    · subst j
      simp only [tilt,if_true,Real.exp_add,sub_eq_add_neg,Real.exp_add,q,k]; ring
    · simp [tilt,eq,sub_eq_add_neg,Real.exp_add,q,mul_comm]
  rw [potential,weights,gram_scale,gram_edit,det_smul,Fintype.card_fin,row_update _ pos,
    ←Real.exp_nat_mul]
  dsimp [k,q,potential]; ring_nf

theorem derivative_equation (r N c:ℝ)
    (ineq:∀s:ℝ,1≤Real.exp (-r*s)*(1+(Real.exp (N*s)-1)*c)) : -r+N*c=0 := by
  let f (s:ℝ) := Real.exp (-r*s)*(1+(Real.exp (N*s)-1)*c)
  have min : IsLocalMin f 0 := by
    apply Filter.Eventually.of_forall
    intro s; simpa [f] using ineq s
  have neg : HasDerivAt (fun s:ℝ => Real.exp (-r*s)) (-r) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).const_mul (-r)).exp)
  have pos : HasDerivAt (fun s:ℝ => Real.exp (N*s)) N 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).const_mul N).exp)
  have hd := (neg.mul (((pos.sub_const 1).mul_const c).const_add 1)).deriv
  have z : deriv f 0= -r+N*c := by simpa [f] using hd
  exact z.symm.trans min.deriv_eq_zero

theorem equal_leverage [Nonempty I] (U:I→Fin r→ℝ) (spark:FullSpark U) (hr:0<r) (rn:r<Fintype.card I) :
    ∃q:I→ℝ,(∀i,0<q i) ∧ (gram U q).PosDef ∧ ∀i,q i*score (gram U q) (U i)=(r:ℝ)/Fintype.card I := by
  obtain ⟨t,mean,minimum⟩ := choose_minimum U spark hr rn
  let q (i:I) := Real.exp (t i)
  obtain ⟨s⟩ : Nonempty (Fin r↪I) := Function.Embedding.nonempty_of_card_le (by simpa using rn.le)
  have pos := (minor_gram U q s (fun i => Real.exp_pos _) spark).1
  refine ⟨q,fun _ => Real.exp_pos _,pos,?_⟩
  intro i
  let c := q i*score (gram U q) (U i)
  have inequation (x:ℝ) : 1≤Real.exp (-(r:ℝ)*x)*(1+(Real.exp ((Fintype.card I:ℝ)*x)-1)*c) := by
    have h := minimum (tilt t i x) ((tilt_mean t i x).trans mean)
    rw [tilt_potential U t i x pos] at h
    apply le_of_mul_le_mul_right _ (show 0<potential U t from pos.det_pos)
    simpa only [one_mul,c,q] using h
  have der := derivative_equation (r:ℝ) (Fintype.card I:ℝ) c inequation
  apply (eq_div_iff (by exact_mod_cast Fintype.card_ne_zero (α := I))).mpr
  dsimp [c] at der; linarith [mul_comm (Fintype.card I:ℝ) (q i*score (gram U q) (U i))]

end Paper7.ReadoutForster

#print axioms Paper7.ReadoutForster.equal_leverage
