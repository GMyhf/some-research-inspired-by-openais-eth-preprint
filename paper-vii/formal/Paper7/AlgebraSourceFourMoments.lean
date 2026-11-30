import Paper7.AlgebraSourceFourChoices

/-! The full joint uniform law: one permutation of all vertices, and two
independent uniform arc choices in each of all floor(N/4) blocks. No
blocks are deleted to create the concentration bound. -/
namespace Paper7.SourceFourMoments
open Finset MainAverage DrawLaw TourSampling SourceFourSpread MainConditional
open scoped Classical BigOperators

variable {N k : ℕ} {O Q : Type} [Fintype O] [Nonempty O] [Fintype Q]

theorem mark_single (g : O → ℚ) (i : Fin k) :
    mean (fun m : Fin k → O => g (m i)) = mean g := by
  have h := mean_refresh (Lens.key i) (fun m : Fin k → O => g (m i))
  simpa only [Lens.key,Function.update_self,mean_const] using h.symm

theorem mark_pair (g h : O → ℚ) (i j : Fin k) (different : i ≠ j) :
    mean (fun m : Fin k → O => g (m i) * h (m j)) = mean g * mean h := by
  have r := mean_refresh (Lens.key i) (fun m : Fin k → O => g (m i) * h (m j))
  simp only [Lens.key,Function.update_self,Function.update_of_ne different.symm,
    AnalysisSplit.mean_scale,mark_single] at r
  rw [show (fun x : O => g x * mean h) = (fun x => mean h * g x) by funext x;ring,
    AnalysisSplit.mean_scale,mul_comm] at r
  exact r.symm

noncomputable def law (Y : Equiv.Perm (Fin N) → (Fin k → O) → ℚ) : ℚ :=
  mean (fun σ => mean (Y σ))

theorem constant (a : ℚ) : law (N:=N) (k:=k) (O:=O) (fun _ _ => a) = a := by
  simp only [law,mean_const]

omit [Nonempty O] in
theorem monotone {f g : Equiv.Perm (Fin N) → (Fin k → O) → ℚ}
    (h : ∀ σ m, f σ m ≤ g σ m) : law f ≤ law g :=
  mean_mono (fun σ => mean_mono (h σ))

omit [Nonempty O] in
theorem sum (Y : Q → Equiv.Perm (Fin N) → (Fin k → O) → ℚ) :
    law (fun σ m => ∑ q, Y q σ m) = ∑ q, law (Y q) := by
  unfold law; simp only [mean_sum]

omit [Nonempty O] in
theorem sub (Y Z : Equiv.Perm (Fin N) → (Fin k → O) → ℚ) :
    law (fun σ m => Y σ m - Z σ m) = law Y - law Z := by
  unfold law; simp only [mean_sub]

omit [Nonempty O] in
theorem add (Y Z : Equiv.Perm (Fin N) → (Fin k → O) → ℚ) :
    law (fun σ m => Y σ m + Z σ m) = law Y + law Z := by
  unfold law; simp only [mean_add]

omit [Nonempty O] in
theorem scale (a : ℚ) (Y : Equiv.Perm (Fin N) → (Fin k → O) → ℚ) :
    law (fun σ m => a * Y σ m) = a * law Y := by
  unfold law; simp only [AnalysisSplit.mean_scale]

def observation (fit : 4*k ≤ N) (f : (End4 ↪ Fin N) → O → ℚ)
    (i : Fin k) (σ : Equiv.Perm (Fin N)) (m : Fin k → O) : ℚ :=
  f (project (actual fit i) σ) (m i)

noncomputable def localMean (f : (End4 ↪ Fin N) → O → ℚ) (p : End4 ↪ Fin N) : ℚ :=
  mean (f p)

theorem expectation (fit : 4*k ≤ N) (f : (End4 ↪ Fin N) → O → ℚ) (i : Fin k) :
    law (observation fit f i) = mean (localMean f) := by
  unfold law observation
  simp only [mark_single]
  exact SourceFourSpread.avg fit (localMean f) i

theorem covariance (large : 8 ≤ N) (fit : 4*k ≤ N)
    (f : (End4 ↪ Fin N) → O → ℚ) (bound : ∀ p o, |f p o| ≤ 1)
    (i j : Fin k) (different : i ≠ j) :
    |law (fun σ m => observation fit f i σ m * observation fit f j σ m) -
      (mean (localMean f))^2| ≤ 32/N := by
  unfold law observation
  simp only [mark_pair _ _ i j different]
  exact SourceFourSpread.pair large fit (localMean f)
    (fun p => mean_abs _ _ (bound p)) i j different

theorem variance (large : 8 ≤ N) (fit : 4*k ≤ N)
    (f : (End4 ↪ Fin N) → O → ℚ) (bound : ∀ p o, |f p o| ≤ 1) :
    law (fun σ m => ((∑ i : Fin k, observation fit f i σ m) -
      k * mean (localMean f))^2) ≤ 33*k := by
  let v := observation fit f
  let a := mean (localMean f)
  have avg (i : Fin k) : law (v i) = a := expectation fit f i
  have prod (i j : Fin k) :
      law (fun σ m => (v i σ m-a)*(v j σ m-a)) =
        law (fun σ m => v i σ m*v j σ m)-a^2 := by
    have form (σ : Equiv.Perm (Fin N)) (m : Fin k → O) :
        (v i σ m-a)*(v j σ m-a) =
        (v i σ m*v j σ m-a*v i σ m)-a*v j σ m+a^2 := by ring
    simp_rw [form]
    rw [add,sub,sub,constant,scale,scale,avg,avg]
    ring
  have cov (i j : Fin k) :
      law (fun σ m => (v i σ m-a)*(v j σ m-a)) ≤
        (if j=i then 1 else 0)+32/N := by
    rw [prod]
    by_cases eq : j=i
    · subst j; rw [if_pos rfl]
      have square (σ : Equiv.Perm (Fin N)) (m : Fin k → O) : v i σ m*v i σ m ≤ 1 := by
        have h : |v i σ m|^2 ≤ (1:ℚ)^2 :=
          (sq_le_sq₀ (abs_nonneg (v i σ m)) (by norm_num : (0:ℚ) ≤ 1)).mpr
          (bound (project (actual fit i) σ) (m i))
        rw [sq_abs,one_pow,pow_two] at h
        exact h
      have h := (monotone square).trans_eq (constant (N:=N) (k:=k) (O:=O) 1)
      linarith only [h,sq_nonneg a,show (0:ℚ) ≤ 32/N by positivity]
    · rw [if_neg eq,zero_add]
      exact (le_abs_self _).trans (covariance large fit f bound i j (Ne.symm eq))
  have row (i : Fin k) : (∑ j : Fin k, ((if j=i then (1:ℚ) else 0)+32/N)) ≤ 33 := by
    simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul]
    have np : (0:ℚ) < N := by exact_mod_cast (show 0<N by omega)
    have kn : (k:ℚ) ≤ N := by exact_mod_cast (show k≤N by omega)
    rw [←mul_div_assoc]
    have h : (k:ℚ)*32/N ≤ 32 := (div_le_iff₀ np).mpr (by linarith)
    linarith
  have form (σ : Equiv.Perm (Fin N)) (m : Fin k → O) :
      (∑ i : Fin k, observation fit f i σ m)-k*mean (localMean f) =
        ∑ i : Fin k, (v i σ m-a) := by simp [v,a,sum_sub_distrib]
  simp_rw [form,pow_two,sum_mul,mul_sum]
  rw [sum]
  calc
    _ ≤ ∑ i : Fin k, (33:ℚ) := by
      apply sum_le_sum; intro i _; rw [sum]
      exact (sum_le_sum (fun j _ => cov i j)).trans (row i)
    _ = _ := by simp [mul_comm]

#print axioms mark_single
#print axioms mark_pair
#print axioms expectation
#print axioms covariance
#print axioms variance
end Paper7.SourceFourMoments
