import Paper7.DegreeThreeCycleContract
import Paper7.GlobalParitySortedCycle
import Mathlib.Tactic.FinCases

/-! The two literal eight-vertex traversals as arc substitutions, with
the inverse contraction derived from the actual local equations. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Xor
open Equiv Equiv.Perm
open scoped Classical

def order (b:Bool):Perm (Fin 8):=if b then
  {toFun:=![0,1,3,2,4,5,7,6],invFun:=![0,1,3,2,4,5,7,6],
   left_inv:=by decide,right_inv:=by decide}
  else
  {toFun:=![7,6,4,5,3,2,0,1],invFun:=![6,7,5,4,2,3,1,0],
   left_inv:=by decide,right_inv:=by decide}

variable {V:Type} [DecidableEq V]
def names (b:Bool):Perm (V⊕Fin 8):=(Equiv.refl V).sumCongr (order b)
def expand (f:Perm V) (a:V) (b:Bool):Perm (V⊕Fin 8):=
  (names b).permCongr (CycleSplice.added (k:=7) f a)

theorem expand_old (f:Perm V) (a x:V) (b:Bool):
    expand f a b (.inl x)=if x=a then .inr (order b 0) else .inl (f x):=by
  simp only [expand,Equiv.permCongr_apply,names,Equiv.sumCongr_symm,
    Equiv.sumCongr_apply,Sum.map_inl,Equiv.refl_apply,Equiv.refl_symm]
  rw [CycleSplice.old]
  split_ifs <;>rfl

theorem expand_next (f:Perm V) (a:V) (b:Bool) (i:Fin 7):
    expand f a b (.inr (order b i.castSucc))=.inr (order b i.succ):=by
  change expand f a b (names b (.inr i.castSucc))=names b (.inr i.succ)
  rw [expand,Equiv.permCongr_apply,Equiv.symm_apply_apply,CycleSplice.at_next]

theorem expand_last (f:Perm V) (a:V) (b:Bool):
    expand f a b (.inr (order b (Fin.last 7)))=.inl (f a):=by
  change expand f a b (names b (.inr (Fin.last 7)))=names b (.inl (f a))
  rw [expand,Equiv.permCongr_apply,Equiv.symm_apply_apply,CycleSplice.at_last]

def points:Fin 8↪(V⊕Fin 8):=⟨Sum.inr,Sum.inr_injective⟩

theorem expand_forward (f:Perm V) (a:V):forward (expand f a true) points (.inl a) (.inl (f a)):=by
  refine ⟨?_,expand_next f a true 0,expand_next f a true 1,expand_next f a true 2,
    expand_next f a true 3,expand_next f a true 4,expand_next f a true 5,
    expand_next f a true 6,expand_last f a true⟩
  rw [expand_old,if_pos rfl]
  rfl

theorem expand_backward (f:Perm V) (a:V):backward (expand f a false) points (.inl a) (.inl (f a)):=by
  refine ⟨?_,expand_next f a false 0,expand_next f a false 1,expand_next f a false 2,
    expand_next f a false 3,expand_next f a false 4,expand_next f a false 5,
    expand_next f a false 6,expand_last f a false⟩
  rw [expand_old,if_pos rfl]
  rfl

variable [Fintype V]

theorem expand_spans (f:Perm V) (a:V) (b:Bool) (tour:f.IsCycleOn Set.univ):
    (expand f a b).IsCycleOn Set.univ:=
  GlobalParitySortedCycle.relabel _ _ (CycleSplice.spans f a tour)

theorem contract_order (g:Perm (V⊕Fin 8)) (tour:g.IsCycleOn Set.univ) (a c:V) (b:Bool)
    (entry:g (.inl a)=.inr (order b 0))
    (steps:∀i:Fin 7,g (.inr (order b i.castSucc))=.inr (order b i.succ))
    (last:g (.inr (order b (Fin.last 7)))=.inl c):
    ∃f:Perm V,f.IsCycleOn Set.univ ∧ f a=c ∧ expand f a b=g:=by
  let h:Perm (V⊕Fin 8):=(names b).symm.permCongr g
  have he:h (.inl a)=.inr 0:=by
    change (names b).symm (g (names b (.inl a)))= _
    change (names b).symm (g (.inl a))= _
    rw [entry]
    exact congrArg Sum.inr ((order b).symm_apply_apply 0)
  have hs (i:Fin 7):h (.inr i.castSucc)=.inr i.succ:=by
    change (names b).symm (g (.inr (order b i.castSucc)))= _
    rw [steps]
    exact congrArg Sum.inr ((order b).symm_apply_apply i.succ)
  have hl:h (.inr (Fin.last 7))=.inl c:=by
    change (names b).symm (g (.inr (order b (Fin.last 7))))= _
    rw [last];rfl
  have ht:h.IsCycleOn Set.univ:=GlobalParitySortedCycle.relabel _ _ tour
  obtain ⟨f,hf,fc,eq⟩:=CycleSplice.contract_spanning h ht a c he hs hl
  refine ⟨f,hf,fc,?_⟩
  rw [expand,eq]
  exact (names b).permCongr.apply_symm_apply g

theorem contract_forward (g:Perm (V⊕Fin 8)) (tour:g.IsCycleOn Set.univ) (a c:V)
    (h:forward g points (.inl a) (.inl c)):
    ∃f:Perm V,f.IsCycleOn Set.univ ∧ f a=c ∧ expand f a true=g:=by
  apply contract_order g tour a c true h.1 ?_ h.2.2.2.2.2.2.2.2
  intro i
  fin_cases i
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.1

theorem contract_backward (g:Perm (V⊕Fin 8)) (tour:g.IsCycleOn Set.univ) (a c:V)
    (h:backward g points (.inl a) (.inl c)):
    ∃f:Perm V,f.IsCycleOn Set.univ ∧ f a=c ∧ expand f a false=g:=by
  apply contract_order g tour a c false h.1 ?_ h.2.2.2.2.2.2.2.2
  intro i
  fin_cases i
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.1

end Paper7.DegreeThreeHamiltonian.Xor
#print axioms Paper7.DegreeThreeHamiltonian.Xor.contract_forward
#print axioms Paper7.DegreeThreeHamiltonian.Xor.contract_backward
