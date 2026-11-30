import Paper7.GlobalLayoutQuery
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform independent single-zero rows, finite arbitrary joint coin
laws, and an attained no instance. Prices below are distinct private
reads of the actual adaptive program, with the sharp factor (K+1)/2. -/
namespace Paper7.GlobalLayout.Query
open Finset
open scoped BigOperators
variable {m K:ℕ}

def swapZero (i:Fin m):Zeros m K×Fin K≃Zeros m K×Fin K where
  toFun a:=(replace a.1 i a.2,a.1 i)
  invFun a:=(replace a.1 i a.2,a.1 i)
  left_inv a:=by rcases a with ⟨z,r⟩;simp [replace]
  right_inv a:=by rcases a with ⟨z,r⟩;simp [replace]

theorem swap_sum (i:Fin m) (f:Zeros m K→ℕ):
    ∑z:Zeros m K,∑r:Fin K,f (replace z i r)=K*∑z:Zeros m K,f z:=by
  calc _=∑u:Zeros m K×Fin K,f ((swapZero i u).1):=by rw [Fintype.sum_prod_type];rfl
       _=∑u:Zeros m K×Fin K,f u.1:=Equiv.sum_comp (swapZero i) (fun u=>f u.1)
       _=_:=by rw [Fintype.sum_prod_type];simp [mul_sum]

theorem distinct (c:Tree (Address m K)) (z:Zeros m K):∑i:Fin m,work c z i=(reads (no z) c).card:=by
  unfold work
  rw [←Fintype.sum_prod_type (fun a:Address m K=>hit (no z) c a)]
  simp [hit]

theorem total (c:Tree (Address m K)) (pos:0<K):
    (K+1)*(∑z:Zeros m K,∑i:Fin m,found c z i)≤2*∑z:Zeros m K,(reads (no z) c).card:=by
  have each (i:Fin m):(K+1)*(∑z:Zeros m K,found c z i)≤2*∑z:Zeros m K,work c z i:=by
    have h:=sum_le_sum (s:=univ) (fun z _=>fibre c z i)
    simp only [←mul_sum] at h
    rw [swap_sum i (fun z=>found c z i),swap_sum i (fun z=>work c z i)] at h
    apply Nat.le_of_mul_le_mul_left (c:=K) _ pos
    nlinarith only [h]
  have all_:=sum_le_sum (s:=univ) (fun i _=>each i)
  simp only [←mul_sum] at all_
  rw [sum_comm (f:=fun i z=>found c z i),sum_comm (f:=fun i z=>work c z i)] at all_
  simpa only [distinct] using all_

variable {Ω:Type} [Fintype Ω]
def average (weight:Ω→ℝ) (f:Ω→ℝ):ℝ:=∑w:Ω,weight w*f w
theorem avg_sum {A:Type} [Fintype A] (weight:Ω→ℝ) (f:Ω→A→ℝ):
    average weight (fun w=>∑i:A,f w i)=∑i:A,average weight (fun w=>f w i):=by
  simp only [average,mul_sum];exact sum_comm

theorem sharp (choose:Ω→Tree (Address m K)) (weight:Ω→ℝ) (positive:∀w,0≤weight w) (eps:ℝ) (pos:0<K)
    (reject:∀z:Zeros m K,average weight (fun w=>(accepts (no z) (choose w):ℝ))≤eps)
    (accept:∀(z:Zeros m K) (i:Fin m),1-eps≤average weight (fun w=>(accepts (yes z i) (choose w):ℝ))):
    ∃z:Zeros m K,(m:ℝ)*(K+1)*(1-2*eps)/2≤average weight (fun w=>((reads (no z) (choose w)).card:ℝ)):=by
  letI:Nonempty (Fin K):=⟨⟨0,pos⟩⟩
  have hits (z:Zeros m K) (i:Fin m):
      1-2*eps≤average weight (fun w=>(found (choose w) z i:ℝ)):=by
    have step (w:Ω):(accepts (yes z i) (choose w):ℝ)≤accepts (no z) (choose w)+found (choose w) z i:=by exact_mod_cast coupled (choose w) z i
    have comp:=sum_le_sum (s:=univ) (fun w _=>mul_le_mul_of_nonneg_left (step w) (positive w))
    simp only [mul_add,sum_add_distrib] at comp
    change average weight _≤average weight _+average weight _ at comp
    linarith [reject z,accept z i]
  have per (z:Zeros m K):(m:ℝ)*(1-2*eps)≤average weight (fun w=>∑i:Fin m,(found (choose w) z i:ℝ)):=by
    rw [avg_sum]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun i _=>hits z i)
  have g:=sum_le_sum (s:=univ) (fun z _=>per z)
  simp only [sum_const,card_univ,nsmul_eq_mul,←avg_sum] at g
  have det (w:Ω):((K:ℝ)+1)*(∑z:Zeros m K,∑i:Fin m,(found (choose w) z i:ℝ))≤2*∑z:Zeros m K,((reads (no z) (choose w)).card:ℝ):=by exact_mod_cast total (choose w) pos
  have h:=sum_le_sum (s:=univ) (fun w _=>mul_le_mul_of_nonneg_left (det w) (positive w))
  have eq_ (A:ℝ) (f:Ω→ℝ): (∑w:Ω,weight w*(A*f w))=A*average weight f:=by
    rw [average,mul_sum];apply sum_congr rfl;intro w _;ring
  rw [eq_,eq_] at h
  have h':(((Fintype.card (Zeros m K):ℕ):ℝ)*(m*(1-2*eps)))*((K:ℝ)+1)≤2*∑z:Zeros m K,average weight (fun w=>((reads (no z) (choose w)).card:ℝ)):=by
    rw [←avg_sum];exact (mul_le_mul_of_nonneg_right g (by positivity)).trans (by simpa only [mul_comm ((K:ℝ)+1)] using h)
  by_contra! bad
  have smaller:=sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun z _=>bad z)
  simp only [sum_const,card_univ,nsmul_eq_mul] at smaller
  nlinarith only [h',smaller]

end Paper7.GlobalLayout.Query
#print axioms Paper7.GlobalLayout.Query.sharp
