import Paper7.MainLayoutBalance

/-! A population can have biased individual cell laws while their
sum is exactly flat. Only pairs with a common seed block contribute
to the total collision error. Summation over all cells costs no
factor in the number of cells. -/
noncomputable section
namespace Paper7.FourCloneMoment.Collision
open MainAverage MainLayout
open scoped Classical BigOperators
variable {Ω E C:Type} [Fintype Ω] [Nonempty Ω] [Fintype E] [DecidableEq E] [Fintype C] [DecidableEq C] [Nonempty C]
def law (color:Ω→E→C) (e:E) (c:C):ℚ:=mean (fun w=>indicator (color w e=c))
omit [Fintype E] [DecidableEq E] [Fintype C] [Nonempty C] in
theorem nonnegative (color:Ω→E→C) (e:E) (c:C):0≤law color e c:=by
  rw [←mean_const (Ω:=Ω) 0];apply mean_mono;intro w;unfold indicator;split <;>norm_num
omit [Fintype E] [DecidableEq E] [Nonempty C] in
theorem normalized (color:Ω→E→C) (e:E):∑c,law color e c=1:=by
  unfold law;rw [←mean_sum]
  have rows (w:Ω):(∑c,indicator (color w e=c))=1:=by simp [indicator]
  simp_rw [rows];exact mean_const 1
def overlap (color:Ω→E→C) (e f:E):ℚ:=∑c,law color e c*law color f c
omit [DecidableEq E] [Nonempty C] in
theorem uniform_sum (color:Ω→E→C) (flat:∀c,∑e,law color e c=(Fintype.card E:ℚ)/Fintype.card C) (e:E):
    ∑f,overlap color e f=(Fintype.card E:ℚ)/Fintype.card C:=by
  unfold overlap;rw [Finset.sum_comm];simp_rw [←Finset.mul_sum,flat]
  rw [←Finset.sum_mul,normalized,one_mul]
theorem energy_ (color:Ω→E→C) (dep:E→Finset E) (K:ℕ)
    (bound:∀e,(dep e).card≤K) (flat:∀c,∑e,law color e c=(Fintype.card E:ℚ)/Fintype.card C)
    (indep:∀e f,f∉dep e→mean (fun w=>indicator (color w e=color w f))=overlap color e f):
    mean (fun w=>energy (color w))≤(Fintype.card E:ℚ)*K:=by
  apply energy_bound;intro e
  have each (f:E):mean (fun w=>indicator (color w e=color w f))≤overlap color e f+indicator (f∈dep e):=by
    by_cases share:f∈dep e
    · rw [indicator,if_pos share];apply (mean_indicator_le_one _).trans
      have pos:0≤overlap color e f:=Finset.sum_nonneg (fun c _=>mul_nonneg (nonnegative color e c) (nonnegative color f c))
      linarith
    · rw [indep e f share];simp [indicator,share]
  have all_:=Finset.sum_le_sum (s:=Finset.univ) (fun f _=>each f)
  rw [Finset.sum_add_distrib,uniform_sum color flat] at all_
  have mass_:(∑f:E,indicator (f∈dep e))=((dep e).card:ℚ):=by simp [indicator]
  rw [mass_] at all_;exact all_.trans (add_le_add_left (by exact_mod_cast bound e) _)
end Paper7.FourCloneMoment.Collision
#print axioms Paper7.FourCloneMoment.Collision.energy_
