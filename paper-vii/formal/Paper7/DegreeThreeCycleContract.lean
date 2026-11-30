import Paper7.DegreeThreeCycleSplice

/-! Contract the genuinely traversed new path, including a proof that
the resulting old permutation is spanning. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.CycleSplice
open Equiv Equiv.Perm
open scoped Classical

theorem split_left {V W:Type} [Finite V] (g:Perm (V⊕W)) (q:Perm W)
    (right:∀w,g (.inr w)=.inr (q w)):∃p:Perm V,g=p.sumCongr q:=by
  have exists_ (x:V):∃y,g (.inl x)=.inl y:=by
    cases eq:g (.inl x) with
    | inl y=>exact ⟨y,rfl⟩
    | inr y=>
      have e:g (.inr (q.symm y))=.inr y:=by rw [right,apply_symm_apply]
      have bad:=g.injective (eq.trans e.symm)
      cases bad
  let next (x:V):V:=(exists_ x).choose
  have on (x:V):g (.inl x)=.inl (next x):=(exists_ x).choose_spec
  have inj:Function.Injective next:=by
    intro x y eq
    exact Sum.inl.inj (g.injective ((on x).trans ((congrArg Sum.inl eq).trans (on y).symm)))
  let p:Perm V:=Equiv.ofBijective next ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨p,?_⟩
  ext x
  cases x with
  | inl x=>exact on x
  | inr w=>exact right w

variable {V:Type} [Fintype V] [DecidableEq V] {k:ℕ}

theorem contract (g:Perm (V⊕Fin (k+1))) (a b:V)
    (entry:g (.inl a)=.inr 0)
    (steps:∀i:Fin k,g (.inr i.castSucc)=.inr i.succ)
    (last:g (.inr (Fin.last k))=.inl b):
    ∃p:Perm V,p a=b ∧ added p a=g:=by
  let h:=swap (.inl b) (.inr (0:Fin (k+1))) * g
  have right (i:Fin (k+1)):h (.inr i)=.inr (finRotate (k+1) i):=by
    refine Fin.lastCases ?_ (fun j=>?_) i
    · dsimp only [h]
      rw [Perm.mul_apply,last,finRotate_last]
      exact swap_apply_left ..
    · dsimp only [h]
      rw [Perm.mul_apply,steps,show finRotate (k+1) j.castSucc=j.succ from finRotate_of_lt j.isLt]
      exact swap_apply_of_ne_of_ne (by simp) (fun eq=>Fin.succ_ne_zero j (Sum.inr.inj eq))
  obtain ⟨p,eq⟩:=split_left h (finRotate (k+1)) right
  have pa:p a=b:=by
    have e:h (.inl a)=.inl b:=by
      dsimp only [h]
      rw [Perm.mul_apply,entry]
      exact swap_apply_right ..
    rw [eq] at e
    exact Sum.inl.inj e
  refine ⟨p,pa,?_⟩
  rw [added,pa,←eq]
  dsimp only [h]
  rw [←mul_assoc,swap_mul_self,one_mul]

theorem contract_spanning (g:Perm (V⊕Fin (k+1))) (tour:g.IsCycleOn Set.univ) (a b:V)
    (entry:g (.inl a)=.inr 0)
    (steps:∀i:Fin k,g (.inr i.castSucc)=.inr i.succ)
    (last:g (.inr (Fin.last k))=.inl b):
    ∃p:Perm V,p.IsCycleOn Set.univ ∧ p a=b ∧ added p a=g:=by
  obtain ⟨p,pa,eq⟩:=contract g a b entry steps last
  exact ⟨p,spans_back p a (eq.symm ▸ tour),pa,eq⟩

end Paper7.DegreeThreeHamiltonian.CycleSplice
#print axioms Paper7.DegreeThreeHamiltonian.CycleSplice.contract_spanning
