import Paper7.NormalBarrierDegreeQueries
import Paper7.NormalBarrierAdaptive
import Paper7.NormalBarrierLearningCost
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Exact finite error contracts for the degree-promised entry interface.
Independent samples are actual lists of assignments; adversaries pin
any specified d distinct original coordinates. -/

namespace Paper7.NormalBarrier
open scoped BigOperators
open CapacityPatternsFinite

variable {V:Type*} [DecidableEq V] [Fintype V]

def projectedCoeff (D:Finset V) (g:Finset V→ZMod 2) (U:Finset V) := if U⊆D then coefficient g U else 0

omit [Fintype V] in
theorem projected_anf (D:Finset V) (g:Finset V→ZMod 2) (X:Finset V) : anf (projectedCoeff D g) X=g (X∩D) := by
  unfold anf projectedCoeff
  rw [←Finset.sum_filter]
  have eq : X.powerset.filter (·⊆D)=(X∩D).powerset := by ext U; simp [Finset.subset_inter_iff]
  rw [eq,subset_sum_coefficient]

def blockTable (D:Finset V) (a:D.powerset) (x:Finset V) := decide (x∩D=a.val)

omit [Fintype V] in
theorem block_degree (D:Finset V) (a:D.powerset) : degreeClass D.card (blockTable D a) := by
  let g (X:Finset V) : ZMod 2 := if X=a.val then 1 else 0
  refine ⟨projectedCoeff D g,?_,?_⟩
  · intro A big
    have outside : ¬A⊆D := fun sub => (not_le_of_gt big) (Finset.card_le_card sub)
    simp [projectedCoeff,outside]
  · funext x
    by_cases e:x∩D=a.val <;> simp [blockTable,anfBits,projected_anf,g,e]

omit [Fintype V] in
theorem block_hit (D:Finset V) (a:D.powerset) : ∃x,blockTable D a x=true :=
  ⟨a.val,by simp [blockTable,Finset.inter_eq_left.mpr (Finset.mem_powerset.mp a.property)]⟩

def pointRead (q:Finset V) (x:Finset V→Bool) := x q

omit [Fintype V] in
theorem random_degree_lower {Ω:Type*} [Fintype Ω] (D:Finset V) (ε:ℝ) (μ:Ω→ℝ)
    (positive:∀ω,0≤μ ω) (P:Ω→Adaptive.Algorithm (Finset V) Bool)
    (zero:Adaptive.probability μ pointRead (fun _ => false) P≤ε)
    (yes:∀f,degreeClass D.card f→(∃x,f x=true)→1-ε≤Adaptive.probability μ pointRead f P) :
    (1-2*ε)*(2:ℝ)^D.card≤Adaptive.expected μ pointRead (fun _ => false) P := by
  classical
  have unit (q:Finset V) : (∑a:D.powerset,Adaptive.detect pointRead (fun _ => false) (blockTable D a) q)≤1 := by
    let x : D.powerset := ⟨q∩D,Finset.mem_powerset.mpr Finset.inter_subset_right⟩
    have bit (a:D.powerset) : Adaptive.detect pointRead (fun _ => false) (blockTable D a) q=if a=x then 1 else 0 := by
      by_cases eq:a=x
      · subst a; simp [Adaptive.detect,pointRead,blockTable,x]
      · have diff : q∩D≠a.val := fun h => eq (Subtype.ext h.symm)
        simp [Adaptive.detect,pointRead,blockTable,diff,eq]
    simp [bit]
  have h := Adaptive.expected_lower pointRead (fun _ => false) (blockTable D) 1 ε unit μ positive P zero
    (fun a => yes _ (block_degree D a) (block_hit D a))
  simp only [Fintype.card_coe,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat,one_mul] at h
  exact h

def rejectRows (c:Finset V→ZMod 2) := Finset.univ.filter (fun X => anf c X=0)

omit [DecidableEq V] in
theorem reject_count (c:Finset V→ZMod 2) : (rejectRows c).card+(witnesses c).card=2^Fintype.card V := by
  classical
  have h := Finset.sum_filter_add_sum_filter_not (Finset.univ:Finset (Finset V)) (fun X => anf c X=0) (fun _ => (1:ℕ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,Fintype.card_finset] at h
  have eq : witnesses c=Finset.univ.filter (fun X => ¬anf c X=0) := by ext X; simp [witnesses]
  rw [eq]
  exact h

theorem sample_failure (c:Finset V→ZMod 2) (d m:ℕ) (dw:d≤Fintype.card V) (width:degreeAtMost d c) (some:∃X,anf c X≠0) :
    let S := Fintype.piFinset (fun _:Fin m => rejectRows c)
    (S.card:ℝ)/((2:ℝ)^Fintype.card V)^m≤Real.exp (-(m:ℝ)/(2:ℝ)^d) := by
  classical
  let w := Fintype.card V
  let R := (rejectRows c).card
  have mw := min_weight d c width some
  have debt := reject_count c
  have non : (0:ℝ)<(2:ℝ)^w := by positivity
  have pay : (R:ℝ)+(2:ℝ)^(w-d)≤(2:ℝ)^w := by exact_mod_cast (Nat.add_le_add_left mw R).trans debt.le
  have powEq : (2:ℝ)^(w-d)*(2:ℝ)^d=(2:ℝ)^w := by rw [←pow_add,Nat.sub_add_cancel dw]
  have frac : (R:ℝ)/(2:ℝ)^w≤1-(2:ℝ)⁻¹^d := by
    have ratio : ((2:ℝ)^d)⁻¹=(2:ℝ)^(w-d)/(2:ℝ)^w := by
      rw [inv_eq_one_div,div_eq_div_iff (by positivity : (2:ℝ)^d≠0) non.ne',one_mul]
      exact powEq.symm
    rw [inv_pow,ratio,le_sub_iff_add_le,←add_div,div_le_one non]
    exact pay
  have one := (Real.add_one_le_exp (-((2:ℝ)^d)⁻¹))
  have low : (R:ℝ)/(2:ℝ)^w≤Real.exp (-((2:ℝ)^d)⁻¹) := by rw [inv_pow] at frac; linarith only [frac,one]
  simp only [Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Nat.cast_pow,←div_pow]
  apply (pow_le_pow_left₀ (by positivity) low m).trans_eq
  rw [←Real.exp_nat_mul]
  congr 1
  ring

end Paper7.NormalBarrier

#print axioms Paper7.NormalBarrier.random_degree_lower
#print axioms Paper7.NormalBarrier.sample_failure
