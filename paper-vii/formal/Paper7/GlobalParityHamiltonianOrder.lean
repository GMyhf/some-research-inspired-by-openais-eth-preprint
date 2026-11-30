import Paper7.HamiltonianWitness
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A directed spanning cycle on at least three vertices cannot close
a two-cycle. After orienting each three-vertex occurrence, strictly
increasing rank away from the unique wrap forces one canonical tour. -/
namespace Paper7.GlobalParityHamiltonianOrder
open Equiv Equiv.Perm
open scoped BigOperators
theorem no_two {V:Type*} [Fintype V] (f:Perm V) (h:f.IsCycleOn Set.univ) (size:2<Fintype.card V) (a:V):f (f a)≠a:=by
  intro back
  have p:(f^2) a=a:=by simpa only [pow_two,Perm.mul_apply] using back
  have h':f.IsCycleOn (Finset.univ:Finset V):=by simpa only [Finset.coe_univ] using h
  have c:((f^2) a=a)↔(Finset.univ:Finset V).card∣2:=h'.pow_apply_eq (Finset.mem_univ a)
  have dv:Fintype.card V∣2:=by simpa only [Finset.card_univ] using c.mp p
  exact (Nat.not_le_of_lt size) (Nat.le_of_dvd (by decide) dv)
theorem triplet {V:Type*} [Fintype V] (f:Perm V) (tour:f.IsCycleOn Set.univ) (size:2<Fintype.card V)
    (a b c:V) (enter:f.symm b=a ∨ f.symm b=c) (exit_:f b=a ∨ f b=c):
    (f a=b ∧ f b=c) ∨ (f c=b ∧ f b=a):=by
  rcases enter with h|h
  · have ab:f a=b:=by rw [←h,Equiv.apply_symm_apply]
    rcases exit_ with rev|next
    · exact False.elim (no_two f tour size a (by rw [ab,rev]))
    · exact .inl ⟨ab,next⟩
  · have cb:f c=b:=by rw [←h,Equiv.apply_symm_apply]
    rcases exit_ with next|rev
    · exact .inr ⟨cb,next⟩
    · exact False.elim (no_two f tour size c (by rw [cb,rev]))
theorem dominates {V:Type*} [Fintype V] (a b:Perm V) (key:V→ℕ) (one:Function.Injective key) (le_:∀v,key (a v)≤key (b v)):a=b:=by
  classical
  have total:(∑i,key (a i))=∑i,key (b i):=(Equiv.sum_comp a key).trans (Equiv.sum_comp b key).symm
  have same:∀v∈(Finset.univ:Finset V),key (a v)=key (b v):=(Finset.sum_eq_sum_iff_of_le (fun i _=>le_ i)).mp total
  ext i;exact one (same i (Finset.mem_univ i))
theorem ascending {n:ℕ} (f:Perm (Fin (n+1))) (go:∀i:Fin n,i.val<(f i.castSucc).val):f=finRotate (n+1):=by
  symm;apply dominates _ _ Fin.val Fin.val_injective
  intro i;refine Fin.lastCases ?_ (fun j=>?_) i
  · rw [finRotate_last];exact Nat.zero_le _
  · rw [show finRotate (n+1) j.castSucc=j.succ from finRotate_of_lt j.isLt];exact go j
#print axioms triplet
#print axioms ascending
end Paper7.GlobalParityHamiltonianOrder

