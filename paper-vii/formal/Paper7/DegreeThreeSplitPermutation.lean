import Paper7.DegreeThreeCycleContract
import Paper7.AlgebraPermissionPathRelabel

/-! Insert one final vertex immediately before the designated start.
The final-to-start arc is exactly the untested closing arc of a path. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Split
open Equiv Equiv.Perm
open scoped Classical
variable {V:Type} [DecidableEq V]

def next (f:Perm V) (s:V):Perm (V⊕Fin 1):=
  swap (.inl s) (.inr 0) * (f.sumCongr (Equiv.refl _))

theorem old (f:Perm V) (s x:V):
    next f s (.inl x)=if f x=s then .inr 0 else .inl (f x):=by
  by_cases h:f x=s
  · simp [next,Perm.mul_apply,h]
  · simp only [next,Perm.mul_apply,Perm.sumCongr_apply,Sum.map_inl,if_neg h]
    exact swap_apply_of_ne_of_ne (fun e=>h (Sum.inl.inj e)) (by simp)

theorem finish (f:Perm V) (s:V):next f s (.inr 0)=.inl s:=by
  simp [next,Perm.mul_apply]

theorem as_splice (f:Perm V) (s:V):next f s=CycleSplice.added (k:=0) f (f.symm s):=by
  unfold next CycleSplice.added
  rw [apply_symm_apply]
  exact congrArg (fun q:Perm (Fin 1)=>swap (.inl s) (.inr (0:Fin 1)) * f.sumCongr q)
    finRotate_one.symm

variable [Fintype V]

theorem spans (f:Perm V) (s:V) (h:f.IsCycleOn Set.univ):
    (next f s).IsCycleOn Set.univ:=by
  rw [as_splice]
  exact CycleSplice.spans f (f.symm s) h

theorem spans_back (f:Perm V) (s:V) (h:(next f s).IsCycleOn Set.univ):
    f.IsCycleOn Set.univ:=by
  rw [as_splice] at h
  exact CycleSplice.spans_back f (f.symm s) h

omit [Fintype V] in
theorem injective (s:V):Function.Injective (fun f:Perm V=>next f s):=by
  intro f g eq
  have h:=mul_left_cancel eq
  apply Equiv.ext
  intro x
  exact Sum.inl.inj (congrArg (fun p:Perm (V⊕Fin 1)=>p (.inl x)) h)

theorem recover (s:V) (g:Perm (V⊕Fin 1)) (closing:g (.inr 0)=.inl s):
    ∃f:Perm V,next f s=g:=by
  let h:=swap (.inl s) (.inr (0:Fin 1))*g
  have right (i:Fin 1):h (.inr i)=.inr ((Equiv.refl (Fin 1)) i):=by
    have eq:i=0:=Subsingleton.elim _ _
    subst i
    dsimp only [h]
    rw [Perm.mul_apply,closing]
    exact swap_apply_left ..
  obtain ⟨f,eq⟩:=CycleSplice.split_left h (Equiv.refl (Fin 1)) right
  refine ⟨f,?_⟩
  rw [next,←eq]
  dsimp only [h]
  rw [←mul_assoc,swap_mul_self,one_mul]

def collapse (s:V):V⊕Fin 1→V:=Sum.elim id (fun _=>s)

omit [Fintype V] in
theorem collapse_next (f:Perm V) (s x:V):collapse s (next f s (.inl x))=f x:=by
  rw [old]
  split_ifs with h
  · exact h.symm
  · rfl

end Paper7.DegreeThreeHamiltonian.Split
#print axioms Paper7.DegreeThreeHamiltonian.Split.recover
#print axioms Paper7.DegreeThreeHamiltonian.Split.spans_back
