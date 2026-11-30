import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Finite uniform averaging, fiber collision variance, and reversible
coordinate replacement. These proofs are independent of graph simplicity
and do not assume that two variables at different incidences are distinct. -/

namespace Paper7.MainAverage
open scoped BigOperators

variable {Ω I B K : Type} [Fintype Ω] [Fintype I] [Fintype B] [Fintype K]

noncomputable def mean (X:Ω→ℚ) : ℚ := (∑ w,X w)/(Fintype.card Ω:ℚ)

theorem mean_mono {X Y:Ω→ℚ} (h:∀w,X w≤Y w) : mean X≤mean Y :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun w _ => h w)) (by positivity)

theorem mean_const [Nonempty Ω] (c:ℚ) : mean (fun _:Ω => c)=c := by
  simp [mean,Finset.sum_const, nsmul_eq_mul, Fintype.card_ne_zero]

theorem mean_sum (X:Ω→I→ℚ) : mean (fun w => ∑i,X w i)=∑i,mean (fun w => X w i) := by
  unfold mean
  rw [Finset.sum_comm,Finset.sum_div]

theorem mean_sub (X Y:Ω→ℚ) : mean (fun w => X w-Y w)=mean X-mean Y := by
  simp [mean,Finset.sum_sub_distrib,sub_div]

theorem mean_add (X Y:Ω→ℚ) : mean (fun w => X w+Y w)=mean X+mean Y := by
  simp [mean,Finset.sum_add_distrib,add_div]

theorem mean_div (X:Ω→ℚ) (b:ℚ) : mean (fun w => X w/b)=mean X/b := by
  unfold mean
  rw [← Finset.sum_div]
  ring

theorem exists_le_mean [Nonempty Ω] (X:Ω→ℚ) : ∃w,X w≤mean X := by
  by_contra! no
  have lt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty) (fun w _ => no w)
  have pos : (0:ℚ)<Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have eq : (Fintype.card Ω:ℚ)*mean X=∑w,X w := by
    unfold mean
    field_simp
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,eq] at lt
  exact (lt_irrefl _ lt)

def indicator (p:Prop) [Decidable p] : ℚ := if p then 1 else 0

theorem indicator_bound (p:Prop) [Decidable p] : indicator p≤1 := by simp [indicator]; split <;> norm_num

theorem sum_indicator_card (p:I→Prop) [DecidablePred p] :
    ∑i, indicator (p i)=(Fintype.card {i:I // p i}:ℚ) := by
  classical
  simp [indicator,Fintype.card_subtype,Finset.sum_boole] 

structure Lens (Ω K:Type) where
  get : Ω→K
  put : Ω→K→Ω
  get_put : ∀w k,get (put w k)=k
  put_get : ∀w,put w (get w)=w
  put_put : ∀w k l,put (put w k) l=put w l

namespace Lens

variable {X Y A C : Type}

def key [DecidableEq X] (x:X) : Lens (X→Y) Y where
  get w := w x
  put w k := Function.update w x k
  get_put _ _ := Function.update_self ..
  put_get _ := Function.update_eq_self ..
  put_put _ _ _ := Function.update_idem ..

def comp (a:Lens X Y) (b:Lens Y A) : Lens X A where
  get w := b.get (a.get w)
  put w k := a.put w (b.put (a.get w) k)
  get_put w k := by simp [a.get_put,b.get_put]
  put_get w := by simp [b.put_get,a.put_get]
  put_put w k l := by simp [a.get_put,a.put_put,b.put_put]

def first : Lens (X×Y) X where
  get := Prod.fst
  put w x := (x,w.2)
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

def prod (a:Lens X Y) (b:Lens A C) : Lens (X×A) (Y×C) where
  get w := (a.get w.1,b.get w.2)
  put w z := (a.put w.1 z.1,b.put w.2 z.2)
  get_put _ _ := by simp [a.get_put,b.get_put]
  put_get _ := by simp [a.put_get,b.put_get]
  put_put _ _ _ := by simp [a.put_put,b.put_put]

def separate (a:Lens Ω K) (other:Ω→K) (stable:∀w k,other (a.put w k)=other w) :
    Ω≃K×{w:Ω // a.get w=other w} where
  toFun w := (a.get w,⟨a.put w (other w),by rw [a.get_put,stable]⟩)
  invFun p := a.put p.2.val p.1
  left_inv w := by simp [a.put_put,a.put_get]
  right_inv p := by
    rcases p with ⟨k,⟨w,hw⟩⟩
    simp [a.get_put,a.put_put,stable,← hw,a.put_get]

theorem mean_collision [Nonempty Ω] [DecidableEq K] (a:Lens Ω K) (other:Ω→K)
    (stable:∀w k,other (a.put w k)=other w) :
    mean (fun w => indicator (a.get w=other w))=1/(Fintype.card K:ℚ) := by
  have card := Fintype.card_congr (a.separate other stable)
  rw [Fintype.card_prod] at card
  have oc : Fintype.card Ω≠0 := Fintype.card_ne_zero
  have kc : Fintype.card K≠0 := fun e => oc (by rw [e,zero_mul] at card; exact card)
  unfold mean
  rw [sum_indicator_card]
  have eqn : (Fintype.card Ω:ℚ)=(Fintype.card K:ℚ)*(Fintype.card {w:Ω // a.get w=other w}:ℚ) := by
    exact_mod_cast card
  field_simp [oc,kc]
  linarith

end Lens

noncomputable def mass [DecidableEq B] (f:I→B) (b:B) : ℚ := ∑i,indicator (f i=b)

omit [Fintype B] in
theorem mass_card [DecidableEq B] (f:I→B) (b:B) :
    mass f b=(Fintype.card {i:I // f i=b}:ℚ) := sum_indicator_card _

omit [Fintype B] in
theorem mass_nonneg [DecidableEq B] (f:I→B) (b:B) : 0≤mass f b := by rw [mass_card]; positivity

theorem mass_sum [DecidableEq B] (f:I→B) : ∑b,mass f b=(Fintype.card I:ℚ) := by
  simp only [mass,indicator]
  rw [Finset.sum_comm]
  simp

theorem square_sum [DecidableEq B] (f:I→B) :
    ∑b,(mass f b)^2=∑i,∑j,indicator (f i=f j) := by
  classical
  simp only [mass,pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [indicator,ite_mul,one_mul,zero_mul]
  simp [eq_comm]

noncomputable def energy [DecidableEq B] (f:I→B) : ℚ :=
  ∑b,(mass f b-(Fintype.card I:ℚ)/Fintype.card B)^2

theorem energy_nonneg [DecidableEq B] (f:I→B) : 0≤energy f := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem energy_term [DecidableEq B] (f:I→B) (b:B) :
    (mass f b-(Fintype.card I:ℚ)/Fintype.card B)^2≤energy f :=
  Finset.single_le_sum (f := fun u => (mass f u-(Fintype.card I:ℚ)/Fintype.card B)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ b)

theorem energy_formula [Nonempty B] [DecidableEq B] (f:I→B) :
    energy f = (∑i,∑j,indicator (f i=f j))-(Fintype.card I:ℚ)^2/Fintype.card B := by
  let d : ℚ := (Fintype.card I:ℚ)/Fintype.card B
  have expansion (u:B) : (mass f u-d)^2=(mass f u)^2-2*mass f u*d+d^2 := by ring
  change ∑u,(mass f u-d)^2=_
  simp only [expansion,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,square_sum,mass_sum]
  dsimp [d]
  field_simp [Fintype.card_ne_zero]
  ring

end Paper7.MainAverage

#print axioms Paper7.MainAverage.Lens.mean_collision
#print axioms Paper7.MainAverage.energy_formula
