import Paper7.DegreeThreeXorLocal

/-! Replace one arc of a permutation by a prescribed path through new
vertices. Spanning is equivalent in both directions. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.CycleSplice
open Equiv Equiv.Perm
open scoped Classical

theorem transfer {V W:Type} [Finite V] (f:Perm V) (g:Perm W) (φ:V→W)
    (step:∀x,g.SameCycle (φ x) (φ (f x))) {x y:V} (same:f.SameCycle x y):
    g.SameCycle (φ x) (φ y):=by
  obtain ⟨k,rfl⟩:=same.exists_nat_pow_eq
  clear same
  induction k with
  | zero=>simpa only [pow_zero,Perm.one_apply] using SameCycle.refl g (φ x)
  | succ k ih=>
    rw [pow_succ',Perm.mul_apply]
    exact ih.trans (step ((f^k) x))

variable {V:Type} [DecidableEq V] {k:ℕ}

def added (f:Perm V) (a:V):Perm (V⊕Fin (k+1)):=
  swap (.inl (f a)) (.inr 0) * (f.sumCongr (finRotate (k+1)))

theorem old (f:Perm V) (a x:V):
    added (k:=k) f a (.inl x)=if x=a then .inr 0 else .inl (f x):=by
  by_cases eq:x=a
  · subst x;simp [added,Perm.mul_apply]
  · have ne:f x≠f a:=fun h=>eq (f.injective h)
    simp only [added,Perm.mul_apply,Perm.sumCongr_apply,Sum.map_inl,if_neg eq]
    exact swap_apply_of_ne_of_ne (fun h=>ne (Sum.inl.inj h)) (by simp)

theorem at_last (f:Perm V) (a:V):
    added (k:=k) f a (.inr (Fin.last k))=.inl (f a):=by
  simp [added,Perm.mul_apply]

theorem at_next (f:Perm V) (a:V) (i:Fin k):
    added f a (.inr i.castSucc)=.inr i.succ:=by
  have ne:(i.succ:Fin (k+1))≠0:=Fin.succ_ne_zero i
  change swap (Sum.inl (f a):V⊕Fin (k+1)) (Sum.inr 0) (Sum.inr (finRotate (k+1) i.castSucc))= _
  rw [show finRotate (k+1) i.castSucc=i.succ from finRotate_of_lt i.isLt]
  exact swap_apply_of_ne_of_ne (by simp) (fun h=>ne (Sum.inr.inj h))

theorem reaches_new (f:Perm V) (a:V) (i:Fin (k+1)):
    (added f a).SameCycle (.inl a) (.inr i):=by
  refine Fin.induction ?_ (fun j ih=>?_) i
  · have h:=(SameCycle.refl (added (k:=k) f a) (.inl a)).apply_right
    simpa only [old,if_pos rfl] using h
  · have h:=(SameCycle.refl (added (k:=k) f a) (.inr j.castSucc)).apply_right
    rw [at_next] at h
    exact ih.trans h

variable [Fintype V]

theorem spans (f:Perm V) (a:V) (tour:f.IsCycleOn Set.univ):
    (added (k:=k) f a).IsCycleOn Set.univ:=by
  let g:=added (k:=k) f a
  have step (x:V):g.SameCycle (.inl x) (.inl (f x)):=by
    by_cases eq:x=a
    · subst x
      have h:=(SameCycle.refl g (.inr (Fin.last k))).apply_right
      change g.SameCycle _ (added f a (.inr (Fin.last k))) at h
      rw [at_last] at h
      exact (reaches_new f a (Fin.last k)).trans h
    · have h:=(SameCycle.refl g (.inl x)).apply_right
      change g.SameCycle _ (added f a (.inl x)) at h
      simpa only [old,if_neg eq] using h
  have reach (y:V⊕Fin (k+1)):g.SameCycle (.inl a) y:=by
    rcases y with y|i
    · exact transfer f g Sum.inl step (tour.2 (Set.mem_univ a) (Set.mem_univ y))
    · exact reaches_new f a i
  exact ⟨g.bijective.bijOn_univ,fun x _ y _=>(reach x).symm.trans (reach y)⟩

theorem spans_back (f:Perm V) (a:V) (tour:(added (k:=k) f a).IsCycleOn Set.univ):
    f.IsCycleOn Set.univ:=by
  let φ:V⊕Fin (k+1)→V:=Sum.elim id (fun _=>a)
  have step (x:V⊕Fin (k+1)):f.SameCycle (φ x) (φ (added f a x)):=by
    rcases x with x|i
    · rw [old]
      split_ifs with eq
      · subst x;exact SameCycle.refl f a
      · exact (SameCycle.refl f x).apply_right
    · refine Fin.lastCases ?_ (fun j=>?_) i
      · rw [at_last];exact (SameCycle.refl f a).apply_right
      · rw [at_next];exact SameCycle.refl f a
  refine ⟨f.bijective.bijOn_univ,?_⟩
  intro x _ y _
  exact transfer (added (k:=k) f a) f φ step
    (tour.2 (Set.mem_univ (.inl x)) (Set.mem_univ (.inl y)))

theorem spans_iff (f:Perm V) (a:V):
    (added (k:=k) f a).IsCycleOn Set.univ↔f.IsCycleOn Set.univ:=
  ⟨spans_back f a,spans f a⟩

end Paper7.DegreeThreeHamiltonian.CycleSplice
#print axioms Paper7.DegreeThreeHamiltonian.CycleSplice.spans_iff
