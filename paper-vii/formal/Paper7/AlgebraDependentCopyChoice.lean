import Paper7.AlgebraDependentCopyMoments

/-! One actual representative from each nonempty unread fibre, with
simultaneous colour margins on the original ambient arc population. -/
namespace Paper7.DependentCopies
open Finset MainAverage
open scoped Classical BigOperators
variable {E Q : Type} [Fintype E] [DecidableEq E] [Fintype Q]
  (A : E → Type) [∀ e, Fintype (A e)] [∀ e, Nonempty (A e)]

def count (cut : Q → (e:E)→A e→Bool) (q : Q) (x : (e:E)→A e) : ℚ :=
  ∑ e,((cut q e (x e)).toNat:ℚ)

noncomputable def target (cut : Q → (e:E)→A e→Bool) (q : Q) : ℚ :=
  ∑ e,mean (fun a:A e=>((cut q e a).toNat:ℚ))

def population (cut : Q → (e:E)→A e→Bool) (q : Q) : ℚ :=
  ∑ e,∑ a:A e,((cut q e a).toNat:ℚ)

omit [Fintype Q] in
theorem centered (cut : Q → (e:E)→A e→Bool) (q : Q) :
    mean (fun x=>(count A cut q x-target A cut q)^2)≤(Fintype.card E:ℚ)/4 := by
  simp only [count,target,←sum_sub_distrib]
  exact bernoulli A (cut q)

theorem representatives (cut : Q → (e:E)→A e→Bool) :
    ∃ x : (e:E)→A e, ∀ q, (count A cut q x-target A cut q)^2≤Fintype.card Q*Fintype.card E/4 := by
  obtain ⟨x,hx⟩ := exists_le_mean (fun x : (e:E)→A e=>∑q,(count A cut q x-target A cut q)^2)
  refine ⟨x,fun q=>?_⟩
  calc
    _≤∑r:Q,(count A cut r x-target A cut r)^2 :=
      single_le_sum (f:=fun r:Q=>(count A cut r x-target A cut r)^2) (fun _ _=>sq_nonneg _) (mem_univ q)
    _≤_ := hx
    _=∑r:Q,mean (fun x=>(count A cut r x-target A cut r)^2) := mean_sum _
    _≤∑_r:Q,(Fintype.card E:ℚ)/4 := sum_le_sum (fun r _=>centered A cut r)
    _=_ := by simp;ring

omit [DecidableEq E] [Fintype Q] in
theorem population_le (K : ℕ) (capacity : ∀ e,Fintype.card (A e)≤K)
    (cut : Q → (e:E)→A e→Bool) (q : Q) : population A cut q≤K*target A cut q := by
  unfold population target
  rw [mul_sum]
  apply sum_le_sum
  intro e _
  let f := fun a:A e=>((cut q e a).toNat:ℚ)
  have pos : (0:ℚ)≤mean f := by
    have h := mean_mono (fun a:A e=>Nat.cast_nonneg (α:=ℚ) (cut q e a).toNat)
    simpa only [mean_const] using h
  have card : (Fintype.card (A e):ℚ)≤K := by exact_mod_cast capacity e
  have nonzero : (Fintype.card (A e):ℚ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have mass : (∑a:A e,f a)=Fintype.card (A e)*mean f := by
    unfold mean
    field_simp
  change (∑a:A e,f a)≤K*mean f
  rw [mass]
  exact mul_le_mul_of_nonneg_right card pos

theorem balanced (K M : ℕ) (positive : 0<K) (capacity : ∀ e,Fintype.card (A e)≤K)
    (ambient : Fintype.card E≤M) (cut : Q → (e:E)→A e→Bool)
    (mass : ∀ q,(9:ℚ)*M*K/100≤population A cut q)
    (room : 2500*Fintype.card Q≤M) :
    ∃ x : (e:E)→A e, ∀ q, (2:ℚ)*M/25≤count A cut q x := by
  obtain ⟨x,hx⟩ := representatives A cut
  have kp : (0:ℚ)<K := by exact_mod_cast positive
  have mq : (0:ℚ)≤M := by positivity
  have small : (2500:ℚ)*Fintype.card Q≤M := by exact_mod_cast room
  have pop : (Fintype.card E:ℚ)≤M := by exact_mod_cast ambient
  refine ⟨x,fun q=>?_⟩
  have lower : (9:ℚ)*M/100≤target A cut q := by
    have h := (mass q).trans (population_le A K capacity cut q)
    nlinarith only [h,kp]
  have bound : (count A cut q x-target A cut q)^2≤((M:ℚ)/100)^2 := by
    have cross := mul_le_mul_of_nonneg_left pop (show (0:ℚ)≤Fintype.card Q by positivity)
    have scale := mul_le_mul_of_nonneg_right small mq
    nlinarith only [hx q,cross,scale]
  have err := (abs_le.mp (abs_le_of_sq_le_sq bound (by positivity : (0:ℚ)≤M/100))).1
  linarith only [lower,err]

#print axioms centered
#print axioms representatives
#print axioms population_le
#print axioms balanced
end Paper7.DependentCopies
