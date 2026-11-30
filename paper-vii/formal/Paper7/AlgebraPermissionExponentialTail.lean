import Paper7.AlgebraPermissionJointMoment

/-! The two-sided 2 exp(-r²/(40N)) bound for disjoint marked blocks
and its simultaneous realization over an arbitrary finite menu. -/

namespace Paper7.PermissionExponentialTail

open Finset Real Equiv DrawLaw PermissionExponentialMean PermissionMarkMoment PermissionJointMoment
open scoped Classical BigOperators

variable {N k : ℕ} {O Q : Type} [Fintype O] [Fintype Q] (fit:6*k≤N)
  (p:Fin k→(End4↪Fin N)→O→ℝ)

abbrev Outcome (N k:ℕ) (O:Type) := Perm (Fin N)→(Fin k→O)→ℝ

theorem monotone (pn:∀i a o,0≤p i a o) {f g:Outcome N k O} (h:∀σ s,f σ s≤g σ s) :
    law fit p f≤law fit p g := by
  apply mono
  intro σ
  exact sum_le_sum (fun s _=>mul_le_mul_of_nonneg_left (h σ s) (positive _ (fun i=>pn i _) s))

theorem constant (pm:∀i a,∑o,p i a o=1) (a:ℝ) : law fit p (fun _ _=>a)=a := by
  unfold law PermissionExponentialMean.expect
  have center (σ:Perm (Fin N)) : ∑s,weight (local_ fit p σ) s*a = a := by
    rw [←sum_mul,distribution (local_ fit p σ) (fun i=>pm i _),one_mul]
  simp only [center,const]

theorem add (f g:Outcome N k O) : law fit p (fun σ s=>f σ s+g σ s)=law fit p f+law fit p g := by
  unfold law PermissionExponentialMean.expect avg
  simp only [mul_add,sum_add_distrib,add_div]

theorem scale (a:ℝ) (f:Outcome N k O) : law fit p (fun σ s=>a*f σ s)=a*law fit p f := by
  unfold law PermissionExponentialMean.expect
  simp_rw [mul_left_comm _ a,←mul_sum]
  exact PermissionExponentialMean.mul .. 

theorem sum (f:Q→Outcome N k O) : law fit p (fun σ s=>∑q,f q σ s)=∑q,law fit p (f q) := by
  unfold law avg PermissionExponentialMean.expect
  simp_rw [mul_sum]
  conv_lhs => enter [1,2,σ];rw [sum_comm]
  rw [sum_comm,sum_div]

noncomputable def hit (r x:ℝ) : ℝ := if r≤|x| then 1 else 0

theorem envelope (r t x:ℝ) (ht:0≤t) :
    hit r x ≤ exp (-(t*r))*(exp (t*x)+exp ((-t)*x)) := by
  by_cases event : r≤|x|
  · rw [hit,if_pos event,mul_add,←Real.exp_add,←Real.exp_add]
    rcases le_or_gt 0 x with pos|neg
    · rw [abs_of_nonneg pos] at event
      have h : 0≤ -(t*r)+t*x := by nlinarith only [mul_le_mul_of_nonneg_left event ht]
      exact ((Real.one_le_exp_iff).mpr h).trans (le_add_of_nonneg_right (Real.exp_nonneg _))
    · rw [abs_of_neg neg] at event
      have h : 0≤ -(t*r)+(-t)*x := by nlinarith only [mul_le_mul_of_nonneg_left event ht]
      exact ((Real.one_le_exp_iff).mpr h).trans (le_add_of_nonneg_left (Real.exp_nonneg _))
  · rw [hit,if_neg event];positivity

variable (v:Fin k→(End4↪Fin N)→O→ℝ)

theorem tail (pn:∀i a o,0≤p i a o) (pm:∀i a,∑o,p i a o=1) (lim:∀i a o,|v i a o|≤1)
    (pos:0<N) (r:ℝ) (nonneg:0≤r) :
    law fit p (fun σ s=>hit r (statistic fit v σ s-average fit p v)) ≤ 2*exp (-(r^2)/(40*N)) := by
  let Y (σ:Perm (Fin N)) (s:Fin k→O) := statistic fit v σ s-average fit p v
  let t := r/(20*N)
  have nh : (0:ℝ)<N := by exact_mod_cast pos
  have tp : 0≤t := div_nonneg nonneg (by positivity)
  have upper := monotone fit p pn (fun σ s=>envelope r t (Y σ s) tp)
  have a := mgf fit p v pn pm lim t
  have b := mgf fit p v pn pm lim (-t)
  have b' : law fit p (fun σ s=>exp ((-t)*Y σ s))≤exp (10*N*t^2) := by
    simpa only [Y,neg_sq] using b
  rw [scale,add] at upper
  apply upper.trans
  calc
    _ ≤ exp (-(t*r))*(exp (10*N*t^2)+exp (10*N*t^2)) := mul_le_mul_of_nonneg_left (add_le_add a b') (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_add,←Real.exp_add,two_mul]
      congr 1 <;> congr 1 <;> dsimp [t] <;> field_simp <;> ring

theorem common (vals:Q→Fin k→(End4↪Fin N)→O→ℝ) (pn:∀i a o,0≤p i a o)
    (pm:∀i a,∑o,p i a o=1) (lim:∀q i a o,|vals q i a o|≤1) (pos:0<N)
    (r:Q→ℝ) (nonneg:∀q,0≤r q) (room:(∑q,2*exp (-((r q)^2)/(40*N)))<1) :
    ∃σ : Perm (Fin N), ∃s : Fin k→O,
      ∀q,|statistic fit (vals q) σ s-average fit p (vals q)| <r q := by
  by_contra! fail
  let indicator (q:Q) (σ:Perm (Fin N)) (s:Fin k→O) := hit (r q) (statistic fit (vals q) σ s-average fit p (vals q))
  have all (σ:Perm (Fin N)) (s:Fin k→O) : 1≤∑q,indicator q σ s := by
    obtain ⟨q,h⟩ := fail σ s
    have exact_ : indicator q σ s=1 := if_pos h
    rw [←exact_]
    apply single_le_sum _ (mem_univ q)
    intro i _
    dsimp only [indicator,hit];split <;> norm_num
  have forced := monotone fit p pn all
  rw [constant fit p pm,sum fit p indicator] at forced
  have estimates := sum_le_sum (s:=univ) (fun q _=>tail fit p (vals q) pn pm (lim q) pos (r q) (nonneg q))
  exact room.not_ge (forced.trans estimates)

#print axioms tail
#print axioms common
end Paper7.PermissionExponentialTail
