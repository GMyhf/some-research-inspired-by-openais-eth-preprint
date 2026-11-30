import Paper7.AlgebraPermissionConditionalWords

/-! A common bias on any finite menu of possibly correlated physical owner
layouts, with each individual coordinate receiving inverse menu size times
its own inverse square-root width. -/

namespace Paper7.PermissionMenuCovariance

open Finset MainAverage WordMoments CommonBias BangCore
open scoped BigOperators Classical

variable {G E : Type} [Fintype G] [Nonempty G] [Fintype E] [Nonempty E]

omit [Nonempty G] in
private theorem square_sum (x : G→ℚ) : (∑ i,x i)^2 ≤ (Fintype.card G:ℚ)*∑ i,(x i)^2 := by
  have pair (i j : G) : 2*x i*x j ≤ (x i)^2+(x j)^2 := by nlinarith [sq_nonneg (x i-x j)]
  have h := sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>pair i j))
  simp only [←mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←sum_mul] at h
  nlinarith only [h]

theorem average_square (X : G → E → ℚ) (lim : ∀ g, (∑ e, mu E*(X g e)^2)≤1/500) :
    (∑ e, mu E*((∑ g, X g e)/Fintype.card G)^2) ≤ 1/500 := by
  let n : ℚ := Fintype.card G
  have pos : 0<n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have sq (e : E) : ((∑ g,X g e)/n)^2 ≤ (∑ g,(X g e)^2)/n := by
    have c : (∑ g, X g e)^2 ≤ n * ∑ g, (X g e)^2 := by
      exact square_sum (fun g=>X g e)
    rw [div_pow]
    apply (div_le_div_iff₀ (pow_pos pos 2) pos).mpr
    exact (mul_le_mul_of_nonneg_right c pos.le).trans_eq (by ring)
  change (∑ e, mu E*((∑ g, X g e)/n)^2) ≤ _
  calc
    _ ≤ ∑ e, mu E*((∑ g, (X g e)^2)/n) := sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (sq e) (by unfold mu; positivity))
    _ = (∑ g, ∑ e, mu E*(X g e)^2)/n := by
      simp_rw [←mul_div_assoc,mul_sum]
      rw [←sum_div,sum_comm]
    _ ≤ (∑ _g : G, (1:ℚ)/500)/n := div_le_div_of_nonneg_right (sum_le_sum (fun g _=>lim g)) pos.le
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul];change n*(1/500)/n=1/500;field_simp

variable {A : G→Type} [∀ g,Fintype (A g)] [∀ g,DecidableEq (A g)] [∀ g,Nonempty (A g)]
  (n : G→ℕ)
  (word : (g:G)→E→Fin (n g)→A g) (group : (g:G)→Fin (n g)→A g→Bool)

noncomputable def feature (i : (g : G) × Fin (n g)) := centered (word i.1) (group i.1) i.2

def weight (i : (g : G) × Fin (n g)) : ℚ := CommonBias.scale (n i.1) / Fintype.card G

theorem menu
    (density : ∀ g w, Fintype.card (Fin (n g)→A g)*SourceUnions.size (word g) w ≤ 38*Fintype.card E)
    (balanced : ∀ g i, 1/10 ≤ mean (fun e=>one (group g i (word g e i))) ∧
      mean (fun e=>one (group g i (word g e i)))≤9/10) :
    ∃ b : E→ℚ, (∀ e, |b e| ≤ 1) ∧ ∀ i : (g:G) × Fin (n g),
      3*CommonBias.scale (n i.1)/(1600*Fintype.card G) ≤ |mean (fun e=>b e*feature n word group i e)| := by
  let φ := feature n word group
  let w := weight n
  have good (i : (g:G)×Fin (n g)) (e : E) : 1/10≤|φ i e| ∧ |φ i e|≤1 :=
    bounded (word i.1) (group i.1) i.2 (balanced i.1 i.2).1 (balanced i.1 i.2).2 e
  have second (i) : 1/100 ≤ ∑ e, mu E*(φ i e)^2 := by
    rw [avg,←mean_const (Ω:=E) (1/100:ℚ)]
    apply mean_mono
    intro e
    have h := (sq_le_sq₀ (by norm_num : 0≤(1:ℚ)/10) (abs_nonneg _)).mpr (good i e).1
    simpa [sq_abs] using h
  have sz : (0:ℚ)<Fintype.card G := by exact_mod_cast Fintype.card_pos
  have one' : (1:ℚ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α:=G)
  have moment' (eps : ((g:G)×Fin (n g))→Bool) :
      (∑ e, mu E * (signedTotal (fun i e=>w i*φ i e) eps e)^2) ≤ 1/100 := by
    let Z (g:G) (e:E) := CommonBias.scale (n g)*signedTotal (centered (word g) (group g)) (fun i=>eps ⟨g,i⟩) e
    have each (g:G) : (∑ e, mu E*(Z g e)^2)≤1/500 := scaled_moment (n g) _
      (by simpa only [Fintype.card_fin] using moment (word g) (group g) 38 (density g) (fun i=>eps ⟨g,i⟩))
    have combo (e:E) : signedTotal (fun i e=>w i*φ i e) eps e = (∑ g, Z g e)/Fintype.card G := by
      unfold signedTotal
      rw [Fintype.sum_sigma,Finset.sum_div]
      apply sum_congr rfl
      intro g _
      dsimp only [Z]
      unfold signedTotal
      rw [mul_sum,Finset.sum_div]
      apply sum_congr rfl
      intro j _
      change bitSign (eps ⟨g,j⟩)*(CommonBias.scale (n g)/Fintype.card G * centered (word g) (group g) j e) = _
      ring
    simp_rw [combo]
    exact (average_square Z each).trans (by norm_num)
  obtain ⟨b,bb,h⟩ := WeightedHybrid.weighted_correlation (fun _:E=>mu E) φ w (1/100)
    (fun _=>by unfold mu;positivity) (fun i=>div_pos (scale_pos _) sz)
    (fun i=>(div_le_one sz).mpr ((scale_unit _).trans one')) (fun i e=>(good i e).2) second moment'
  refine ⟨b,bb,fun i=>?_⟩
  have H := h i
  have obs : (∑ e, mu E*b e*φ i e)=mean (fun e=>b e*φ i e) := by
    simp_rw [mul_assoc]
    exact avg _
  rw [obs] at H
  apply le_trans _ H
  change 3*CommonBias.scale (n i.1)/(1600*Fintype.card G) ≤ 3*(1/100)*(CommonBias.scale (n i.1)/Fintype.card G)/16
  exact (by ring : 3*CommonBias.scale (n i.1)/(1600*Fintype.card G)=3*(1/100)*(CommonBias.scale (n i.1)/Fintype.card G)/16).le

#print axioms average_square
#print axioms menu

end Paper7.PermissionMenuCovariance
