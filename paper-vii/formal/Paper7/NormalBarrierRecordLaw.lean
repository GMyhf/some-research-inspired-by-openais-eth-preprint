import Paper7.NormalBarrierMatchBox
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Finite, independently biased original bits. Cylinders, Cartesian
rectangles, positive association and coverage are proved for the
actual finite weights, including zero-probability configurations. -/

noncomputable section
namespace Paper7.NormalBarrier.Records
open scoped BigOperators
open Classical in
def ind (P:Prop) : ℝ := if P then 1 else 0

theorem ind_true : ind True=1 := by simp [ind]
theorem ind_false : ind False=0 := by simp [ind]
theorem ind_nonneg (P:Prop) : 0≤ind P := by by_cases h:P <;> simp [ind,h]
theorem ind_le_one (P:Prop) : ind P≤1 := by by_cases h:P <;> simp [ind,h]
theorem ind_mono {P Q:Prop} (h:P→Q) : ind P≤ind Q := by by_cases p:P <;> by_cases q:Q <;> simp_all [ind]
theorem ind_and (P Q:Prop) : ind (P∧Q)=ind P*ind Q := by by_cases p:P <;> by_cases q:Q <;> simp [ind,p,q]
theorem ind_forall {D:Type*} [Fintype D] (P:D→Prop) : ind (∀i,P i)=∏i,ind (P i) := by
  by_cases yes:∀i,P i
  · simp [ind,yes]
  · obtain ⟨i,no⟩ := not_forall.mp yes
    rw [show ind (∀i,P i)=0 by simp [ind,yes]]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ind,no])).symm

def mass {A:Type*} [Fintype A] (w:A→ℝ) (P:A→Prop) := ∑x,w x*ind (P x)

theorem mass_nonneg {A:Type*} [Fintype A] {w:A→ℝ} (hw:∀x,0≤w x) (P:A→Prop) : 0≤mass w P :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (hw x) (ind_nonneg _))

theorem mass_mono {A:Type*} [Fintype A] {w:A→ℝ} (hw:∀x,0≤w x) {P Q:A→Prop} (h:∀x,P x→Q x) :
    mass w P≤mass w Q := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (ind_mono (h x)) (hw x))

theorem mass_cover {A J:Type*} [Fintype A] [Fintype J] {w:A→ℝ} (hw:∀x,0≤w x) {P:A→Prop} {Q:J→A→Prop}
    (cover:∀x,P x→∃j,Q j x) : mass w P≤∑j,mass w (Q j) := by
  have point (x:A) : ind (P x)≤∑j,ind (Q j x) := by
    by_cases h:P x
    · obtain ⟨j,hj⟩ := cover x h
      exact (show ind (P x)=ind (Q j x) by simp [ind,h,hj]).le.trans (Finset.single_le_sum (f := fun a => ind (Q a x)) (fun a _ => ind_nonneg (Q a x)) (Finset.mem_univ j))
    · rw [show ind (P x)=0 by simp [ind,h]]; exact Finset.sum_nonneg (fun _ _ => ind_nonneg _)
  unfold mass
  rw [Finset.sum_comm (γ := J)]
  simp_rw [←Finset.mul_sum]
  exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (point x) (hw x))

def coin (p:ℝ) (b:Bool) := if b then 1-p else p
def mu {I:Type*} [Fintype I] (p:ℝ) (x:I→Bool) := ∏i,coin p (x i)

theorem coin_nonneg {p:ℝ} (hp:0≤p) (hp':p≤1) (b:Bool) : 0≤coin p b := by cases b <;> simp [coin,hp,hp']
theorem mu_nonneg {I:Type*} [Fintype I] {p:ℝ} (hp:0≤p) (hp':p≤1) (x:I→Bool) : 0≤mu p x :=
  Finset.prod_nonneg (fun _ _ => coin_nonneg hp hp' _)

theorem prob_all (I:Type*) [Fintype I] [DecidableEq I] (p:ℝ) : ∑x:I→Bool,mu p x=1 := by
  classical
  rw [show (∑x:I→Bool,mu p x)=∏_i:I,∑b:Bool,coin p b by rw [Fintype.prod_sum]; rfl]
  simp [coin]

theorem coordinates {I:Type*} [Fintype I] [DecidableEq I] (p:ℝ) (Q:I→Bool→Prop) :
    mass (mu p) (fun x => ∀i,Q i (x i))=∏i,∑b:Bool,coin p b*ind (Q i b) := by
  classical
  simp only [mass,mu,ind_forall,←Finset.prod_mul_distrib,Fintype.prod_sum]

theorem fixed {I:Type*} [Fintype I] [DecidableEq I] (p:ℝ) (s:Finset I) (b:Bool) :
    mass (mu p) (fun x => ∀i∈s,x i=b)=coin p b^s.card := by
  classical
  rw [coordinates p (fun i v => i∈s→v=b)]
  have each (i:I) : ∑z:Bool,coin p z*ind (i∈s→z=b)=(if i∈s then coin p b else 1) := by
    cases b <;> by_cases h:i∈s <;> simp [coin,ind,h]
  simp only [each,Finset.prod_ite_mem,Finset.univ_inter,Finset.prod_const]

theorem pair_mass {A B:Type*} [Fintype A] [Fintype B] (f:A→ℝ) (g:B→ℝ) (P:A→Prop) (Q:B→Prop) :
    mass (fun z:A×B => f z.1*g z.2) (fun z => P z.1∧Q z.2)=mass f P*mass g Q := by
  simp only [mass,Fintype.sum_prod_type,ind_and,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _; ring

def zip (I:Type*) (A B:Type*) : (I→A×B)≃(I→A)×(I→B) where
  toFun z := (fun i => (z i).1,fun i => (z i).2)
  invFun xy i := (xy.1 i,xy.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem pair_coordinates {I:Type*} [Fintype I] [DecidableEq I] (p:ℝ) (Q:I→Bool→Bool→Prop) :
    mass (fun z:(I→Bool)×(I→Bool) => mu p z.1*mu p z.2) (fun z => ∀i,Q i (z.1 i) (z.2 i))=
      ∏i,∑z:Bool×Bool,coin p z.1*coin p z.2*ind (Q i z.1 z.2) := by
  classical
  rw [mass,←Equiv.sum_comp (zip I Bool Bool)]
  simp only [zip,Equiv.coe_fn_mk,mu,ind_forall,←Finset.prod_mul_distrib,Fintype.prod_sum]

end Paper7.NormalBarrier.Records

#print axioms Paper7.NormalBarrier.Records.pair_coordinates
