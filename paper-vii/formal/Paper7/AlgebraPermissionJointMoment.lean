import Paper7.AlgebraPermissionMarkMoment
import Paper7.AlgebraPermissionPermutationMoment
import Paper7.AlgebraPermissionBlockSensitivity

/-! Exponential moment of an actual common vertex permutation together
with per-block independent marks whose laws can depend on their four
endpoints. The two stages pay 16N and 4k in the variance parameter. -/

namespace Paper7.PermissionJointMoment

open Finset Real Equiv DrawLaw TourSampling PermissionExponentialMean PermissionMarkMoment
open scoped Classical BigOperators

variable {N k : ℕ} {O : Type} [Fintype O] (fit:6*k≤N)
    (p v : Fin k→(End4↪Fin N)→O→ℝ)

def local_ (f:Fin k→(End4↪Fin N)→O→ℝ) (σ:Perm (Fin N)) (i:Fin k) := f i (project (BlockSpread.actual fit i) σ)
noncomputable def law (Y:Perm (Fin N)→(Fin k→O)→ℝ) :=
  avg (fun σ=>PermissionExponentialMean.expect (weight (local_ fit p σ)) (Y σ))

noncomputable def statistic (σ:Perm (Fin N)) := value (local_ fit v σ)
noncomputable def average := avg (fun σ=>means (local_ fit p σ) (local_ fit v σ))

theorem single (P g:Fin k→O→ℝ) (pm:∀i,∑o,P i o=1) (i:Fin k) :
    PermissionExponentialMean.expect (weight P) (fun s=>g i (s i)) =
      PermissionExponentialMean.expect (P i) (g i) := by
  let A (j:Fin k) (o:O) := P j o*(if j=i then g j o else 1)
  have advance (s:Fin k→O) : ∏j,A j (s j)=weight P s*g i (s i) := by
    simp only [A,weight,prod_mul_distrib]
    simp
  have each (j:Fin k) : ∑o,A j o=if j=i then PermissionExponentialMean.expect (P i) (g i) else 1 := by
    by_cases e:j=i
    · subst j;simp [A,PermissionExponentialMean.expect]
    · simp [A,e,pm]
  unfold PermissionExponentialMean.expect
  simp_rw [←advance]
  rw [←Fintype.prod_sum]
  simp [each,PermissionExponentialMean.expect]

theorem mean_eq (pm:∀i a,∑o,p i a o=1) : law fit p (statistic fit v)=average fit p v := by
  unfold law average statistic means
  congr 1
  funext σ
  unfold value PermissionExponentialMean.expect
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun i _=>single (local_ fit p σ) (local_ fit v σ) (fun j=>pm j _) i)

theorem mgf (pn:∀i a o,0≤p i a o) (pm:∀i a,∑o,p i a o=1) (lim:∀i a o,|v i a o|≤1) (t:ℝ) :
    law fit p (fun σ s=>exp (t*(statistic fit v σ s-average fit p v)))≤exp (10*N*t^2) := by
  let m (σ:Perm (Fin N)) := means (local_ fit p σ) (local_ fit v σ)
  let G (i:Fin k) (a:End4↪Fin N) := PermissionExponentialMean.expect (p i a) (v i a)
  have link : PermissionPermCoupling.bounded m 4 := PermissionBlockSensitivity.bound fit G
    (fun i a=>cap (p i a) (v i a) (pn i a) (pm i a) (lim i a))
  have perm := PermissionPermutationMoment.moment N 4 (by norm_num) t m link
  let D := exp (k*2^2*t^2/2)
  have step (σ:Perm (Fin N)) : PermissionExponentialMean.expect (weight (local_ fit p σ))
        (fun s=>exp (t*(statistic fit v σ s-average fit p v))) ≤ D*exp (t*(m σ-avg m)) := by
    have split (s:Fin k→O) : exp (t*(statistic fit v σ s-average fit p v))=
        exp (t*(statistic fit v σ s-m σ))*exp (t*(m σ-avg m)) := by
      rw [←Real.exp_add];congr 1;dsimp only [average,m];ring
    simp_rw [split]
    unfold PermissionExponentialMean.expect
    simp only [←mul_assoc,←sum_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    simpa only [Fintype.card_fin] using conditional (local_ fit p σ) (local_ fit v σ)
      (fun i=>pn i _) (fun i=>pm i _) (fun i=>lim i _) t
  calc
    _ ≤ avg (fun σ=>D*exp (t*(m σ-avg m))) := mono step
    _ = D*avg (fun σ=>exp (t*(m σ-avg m))) := PermissionExponentialMean.mul .. 
    _ ≤ D*exp (N*4^2*t^2/2) := mul_le_mul_of_nonneg_left perm (Real.exp_nonneg _)
    _ ≤ _ := by
      dsimp only [D];rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have kn : (k:ℝ)≤N := by exact_mod_cast (show k≤N by omega)
      nlinarith only [mul_le_mul_of_nonneg_right kn (sq_nonneg t)]

#print axioms mean_eq
#print axioms mgf
end Paper7.PermissionJointMoment
