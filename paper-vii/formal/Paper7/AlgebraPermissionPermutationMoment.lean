import Paper7.AlgebraPermissionPermCoupling

/-! Uniform-permutation exponential concentration with the single
transposition sensitivity, proved by the exact fiber coupling at each
of the N exposed permutation coordinates. -/

namespace Paper7.PermissionPermutationMoment

open Equiv Finset Real PermissionExponentialMean PermissionPermCoupling
open scoped Classical BigOperators

theorem centered {X:Type} [Fintype X] [Nonempty X] (μ:X→ℝ) (a:ℝ)
    (close : ∀p q,|μ p-μ q|≤a) (p:X) : |μ p-avg μ|≤a := by
  have expression : avg (fun q=>μ p-μ q)=μ p-avg μ := by rw [sub,const]
  rw [←expression]
  exact abs_le.mpr ⟨(const (X:=X) (-a)).symm.le.trans (mono (fun q=>(abs_le.mp (close p q)).1)),
    (mono (fun q=>(abs_le.mp (close p q)).2)).trans_eq (const a)⟩

theorem moment (N:ℕ) (a:ℝ) (pos:0<a) (t:ℝ) (f : Perm (Fin N)→ℝ) (cap:bounded f a) :
    avg (fun s=>exp (t*(f s-avg f)))≤exp (N*a^2*t^2/2) := by
  induction N with
  | zero =>
    have all (s:Perm (Fin 0)) : f s=f 1 := congrArg f (Subsingleton.elim ..)
    rw [funext all]
    simp only [const,sub_self,mul_zero,Real.exp_zero,Nat.cast_zero,zero_mul,zero_div,le_refl]
  | succ n ih =>
    let X (p:Fin (n+1)) (s:Perm (Fin n)) := f (lift p s)
    let μ (p:Fin (n+1)) := avg (X p)
    have law : avg f=avg μ := PermissionPermCoupling.split f
    have drift' (p:Fin (n+1)) : |μ p-avg μ|≤a :=
      centered μ a (fun p q=>drift f a cap q p) p
    have zero : avg (fun p=>μ p-avg μ)=0 := by rw [sub,const,sub_self]
    have area := uniform (fun p=>μ p-avg μ) zero a pos drift' t
    let C := exp (n*a^2*t^2/2)
    have conditional (p:Fin (n+1)) : avg (fun s=>exp (t*(X p s-avg f))) ≤
        C*exp (t*(μ p-avg μ)) := by
      have fact (s:Perm (Fin n)) : exp (t*(X p s-avg f))=
          exp (t*(μ p-avg μ))*exp (t*(X p s-μ p)) := by
        rw [←Real.exp_add,law]
        congr 1;ring
      simp_rw [fact]
      rw [PermissionExponentialMean.mul,mul_comm C]
      exact mul_le_mul_of_nonneg_left (ih (X p) (branch f a cap p)) (Real.exp_nonneg _)
    rw [PermissionPermCoupling.split]
    calc
      _ ≤ avg (fun p=>C*exp (t*(μ p-avg μ))) := mono conditional
      _ = C*avg (fun p=>exp (t*(μ p-avg μ))) := PermissionExponentialMean.mul .. 
      _ ≤ C*exp (a^2*t^2/2) := mul_le_mul_of_nonneg_left area (Real.exp_nonneg _)
      _ = _ := by change exp _*exp _=exp _;rw [←Real.exp_add,Nat.cast_succ];congr 1;ring

#print axioms centered
#print axioms moment
end Paper7.PermissionPermutationMoment
