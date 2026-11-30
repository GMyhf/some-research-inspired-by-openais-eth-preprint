import Paper7.HamiltonianClock
import Mathlib.GroupTheory.Perm.Fin

/-! A rooted Hamiltonian traversal corresponds to one spanning
permutation, without the unwanted multiplicity of a matrix trace. -/

namespace Paper7.RootedWalk

open Equiv Equiv.Perm
open scoped BigOperators Classical

theorem rotation_spans (n : ℕ) : (finRotate n).IsCycleOn Set.univ := by
  rcases n with _|(_|n)
  · exact isCycleOn_of_subsingleton _ _
  · change (finRotate 1).IsCycleOn Set.univ
    exact isCycleOn_of_subsingleton _ _
  · have hh := isCycle_finRotate (n:=n) |>.isCycleOn
    have hs : {x : Fin (n+2) | finRotate (n+2) x≠x}=Set.univ := by
      ext x
      simp
    rwa [hs] at hh

variable {n : ℕ} (root : Fin (n+1))

abbrev Orders := {e : Perm (Fin (n+1)) // e 0=root}
abbrev Cycles := {f : Perm (Fin (n+1)) // f.IsCycleOn Set.univ}

def successor (e : Perm (Fin (n+1))) : Perm (Fin (n+1)) :=
  e*finRotate (n+1)*e⁻¹

theorem successor_on (e : Perm (Fin (n+1))) (i : Fin (n+1)) :
    successor e (e i)=e (finRotate (n+1) i) := by simp [successor,Perm.mul_apply]

theorem successor_spans (e : Perm (Fin (n+1))) : (successor e).IsCycleOn Set.univ := by
  have hh := (rotation_spans (n+1)).conj (g:=e)
  simpa [successor,Set.image_univ] using hh

noncomputable def orderOf (f : Perm (Fin (n+1))) (hf : f.IsCycleOn Set.univ) : Perm (Fin (n+1)) :=
  (finCongr (Fintype.card_fin (n+1)).symm).trans (HamiltonianClock.orbit f root hf)

theorem orderOf_apply (f : Perm (Fin (n+1))) (hf : f.IsCycleOn Set.univ) (i : Fin (n+1)) :
    orderOf root f hf i=(f^i.val) root := rfl

theorem orderOf_zero (f : Perm (Fin (n+1))) (hf : f.IsCycleOn Set.univ) :
    orderOf root f hf 0=root := rfl

theorem orderOf_next (f : Perm (Fin (n+1))) (hf : f.IsCycleOn Set.univ) (i : Fin (n+1)) :
    orderOf root f hf (finRotate (n+1) i)=f (orderOf root f hf i) := by
  by_cases h : i=Fin.last n
  · subst i
    rw [finRotate_last,orderOf_zero,orderOf_apply,← Perm.mul_apply,← pow_succ']
    have hc : f.IsCycleOn (Finset.univ : Finset (Fin (n+1))) := by simpa using hf
    have hh := hc.pow_card_apply (Finset.mem_univ root)
    simpa only [Fin.val_last,Finset.card_univ,Fintype.card_fin] using hh.symm
  · rw [orderOf_apply,coe_finRotate_of_ne_last h,pow_succ',Perm.mul_apply,orderOf_apply]

theorem order_unique (e : Perm (Fin (n+1))) (f : Perm (Fin (n+1)))
    (hf : f.IsCycleOn Set.univ) (hroot : e 0=root)
    (hnext : ∀ i,e (finRotate (n+1) i)=f (e i)) : e=orderOf root f hf := by
  apply Equiv.ext
  intro i
  induction i using Fin.induction with
  | zero => exact hroot.trans (orderOf_zero root f hf).symm
  | succ i ih =>
    have he := hnext i.castSucc
    have hn : finRotate (n+1) i.castSucc=i.succ := finRotate_of_lt i.isLt
    rw [hn,ih] at he
    exact he.trans ((orderOf_next root f hf i.castSucc).symm.trans
      (congrArg (orderOf root f hf) hn))

noncomputable def cycleEquiv : Orders root ≃ Cycles (n:=n) where
  toFun e := ⟨successor e.val,successor_spans e.val⟩
  invFun f := ⟨orderOf root f.val f.property,orderOf_zero root f.val f.property⟩
  left_inv e := by
    apply Subtype.ext
    exact (order_unique root e.val (successor e.val) (successor_spans e.val) e.property
      (fun i => (successor_on e.val i).symm)).symm
  right_inv f := by
    apply Subtype.ext
    apply Equiv.ext
    intro v
    obtain ⟨i,rfl⟩ := (orderOf root f.val f.property).surjective v
    rw [successor_on,orderOf_next]

theorem edge_product {R : Type*} [CommMonoid R] (X : Fin (n+1)×Fin (n+1) → R)
    (e : Orders root) :
    (∏ i, X (e.val i,e.val (finRotate (n+1) i)))=
      ∏ v, X (v,(cycleEquiv root e).val v) := by
  rw [← Equiv.prod_comp e.val (fun v => X (v,(cycleEquiv root e).val v))]
  apply Finset.prod_congr rfl
  intro i _
  rw [show (cycleEquiv root e).val=successor e.val from rfl,successor_on]

#print axioms rotation_spans
#print axioms orderOf_next
#print axioms order_unique
#print axioms cycleEquiv
#print axioms edge_product

end Paper7.RootedWalk
