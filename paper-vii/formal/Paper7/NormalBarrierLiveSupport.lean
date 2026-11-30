import Paper7.NormalBarrierMixedCuts

/-! Uniform expectations of the two actual, separately active support
counts. Each side can have its own cap; all cuts and sharing are allowed. -/

noncomputable section
namespace Paper7.NormalBarrier.Fourier
open scoped BigOperators
open DNNF Crossing QuadraticVerifier
variable {V J:Type} [Fintype V] [LinearOrder V] [Fintype J]

def live {A:Type*} (f:J→A→ℂ) (z:A) := (Finset.univ.filter (fun j => f j z≠0)).card

theorem meanR_mono {A:Type*} [Fintype A] {f g:A→ℝ} (h:∀x,f x≤g x) : meanR f≤meanR g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

theorem live_energy {A:Type*} [Fintype A] (f:J→A→ℂ) (B:ℝ) (bound:∀j z,‖f j z‖≤B) :
    ∑j,second (f j)≤B^2*meanR (fun z => (live f z:ℝ)) := by
  let v (j:J) (z:A) := ‖f j z‖^2
  have point (z:A) : ∑j,v j z≤B^2*(live f z:ℝ) := by
    let K := Finset.univ.filter (fun j => f j z≠0)
    have restrict : ∑j,v j z=∑j∈K,v j z := by
      apply (Finset.sum_subset (Finset.subset_univ K) _).symm
      intro j _ notin
      have zero : f j z=0 := by simpa [K] using notin
      simp [v,zero]
    rw [restrict]
    calc
      _ ≤ ∑_j∈K,B^2 := Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (bound j z) 2)
      _ = _ := by simp [K,live,mul_comm]
  change ∑j,meanR (v j)≤_
  rw [←meanR_sum]
  exact (meanR_mono point).trans_eq (by simp only [meanR,←Finset.mul_sum,mul_div_assoc])

theorem exact_energy [Nonempty J] (G:Graph V) (t:J→Term V) (eq:∀z,value t z=target G z) :
    (Real.sqrt ((2:ℝ)^minRank G t)-1)/2≤Real.sqrt (energyA t*energyB t) := by
  let d := Real.sqrt ((2:ℝ)^minRank G t)
  have dp : 0<d := Real.sqrt_pos.mpr (by positivity)
  have h := approximation G t
  have e : error G t=0 := by simp [error,eq,meanR]
  rw [e,zero_add] at h
  change (1-d⁻¹)/2≤d⁻¹*_ at h
  have h' := mul_le_mul_of_nonneg_left h dp.le
  field_simp [ne_of_gt dp] at h'
  change (d-1)/2≤_
  linarith only [h']

theorem exact_support [Nonempty J] (G:Graph V) (t:J→Term V) (A B:ℝ)
    (a:0≤A) (b:0≤B) (fa:∀j z,‖(t j).first z‖≤A) (gb:∀j z,‖(t j).last z‖≤B)
    (eq:∀z,value t z=target G z) :
    (Real.sqrt ((2:ℝ)^minRank G t)-1)/2≤A*B*Real.sqrt
      (meanR (fun z => (live (fun j => (t j).first) z:ℝ))*meanR (fun z => (live (fun j => (t j).last) z:ℝ))) := by
  let aN := meanR (fun z => (live (fun j => (t j).first) z:ℝ))
  let bN := meanR (fun z => (live (fun j => (t j).last) z:ℝ))
  have ap : 0≤aN := meanR_nonneg _ (fun _ => Nat.cast_nonneg _)
  have bp : 0≤bN := meanR_nonneg _ (fun _ => Nat.cast_nonneg _)
  have p := live_energy (fun j => (t j).first) A fa
  have q := live_energy (fun j => (t j).last) B gb
  have bound : energyA t*energyB t≤(A*B)^2*(aN*bN) := by
    calc
      _ ≤ (A^2*aN)*(B^2*bN) := mul_le_mul p q (Finset.sum_nonneg (fun _ _ => second_nonneg _)) (mul_nonneg (sq_nonneg _) ap)
      _ = _ := by ring
  calc
    _ ≤ _ := exact_energy G t eq
    _ ≤ _ := Real.sqrt_le_sqrt bound
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (mul_nonneg a b)]

theorem exact_bounded [Nonempty J] (G:Graph V) (t:J→Term V) (A B:ℝ) (T:ℕ)
    (a:0≤A) (b:0≤B) (fa:∀j z,‖(t j).first z‖≤A) (gb:∀j z,‖(t j).last z‖≤B)
    (ca:∀z,live (fun j => (t j).first) z≤T) (cb:∀z,live (fun j => (t j).last) z≤T)
    (eq:∀z,value t z=target G z) :
    (Real.sqrt ((2:ℝ)^minRank G t)-1)/2≤T*A*B := by
  have av {f:J→Cube V→ℂ} (c:∀z,live f z≤T) : meanR (fun z => (live f z:ℝ))≤T := by
    have bound := meanR_mono (f := fun z => (live f z:ℝ)) (g := fun _ => (T:ℝ)) (fun z => Nat.cast_le.mpr (c z))
    simpa [meanR] using bound
  have h := mul_le_mul (av ca) (av cb) (meanR_nonneg _ (fun _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have root := Real.sqrt_le_sqrt h
  rw [←sq,Real.sqrt_sq (Nat.cast_nonneg T)] at root
  exact (exact_support G t A B a b fa gb eq).trans ((mul_le_mul_of_nonneg_left root (mul_nonneg a b)).trans_eq (by ring))

theorem mixed_family (m:ℕ) (hm:0<m) :
    ∃G:Graph (Fin (4*m)),(∀v,(G.adj v).card≤64) ∧
      ∀{K:Type} [Fintype K] [Nonempty K] (t:K→Term (Fin (4*m))),
        (∀j,Balanced (4*m) (t j).side)→4*m≤99840*minRank G t := by
  obtain ⟨G,deg,matchings⟩ := family m hm
  refine ⟨G,deg,?_⟩
  intro K inst ne t balanced
  obtain ⟨j,_,eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j => rank (crossMap (graphMatrix G) (t j).side))
  obtain ⟨M,hs⟩ := matchings (t j).side (balanced j)
  exact hs.trans (Nat.mul_le_mul_left _ ((matching_rank M).trans_eq eq.symm))

end Paper7.NormalBarrier.Fourier

#print axioms Paper7.NormalBarrier.Fourier.exact_support
#print axioms Paper7.NormalBarrier.Fourier.mixed_family
