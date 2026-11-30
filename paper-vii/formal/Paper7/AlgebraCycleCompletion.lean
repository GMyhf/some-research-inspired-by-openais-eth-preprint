import Paper7.AlgebraPositiveRectangles

/-! Contract a prescribed outgoing arc of a spanning permutation.
The surviving unrestricted tails keep their cardinality. Recursing
gives the sharp factorial completion budget on arbitrary prescribed arcs. -/

namespace Paper7.CycleCompletion
open Equiv Equiv.Perm Finset
open scoped Classical BigOperators
universe u
variable {X:Type u} [Fintype X] [DecidableEq X]

abbrev Spanning (X:Type*) := {f:Perm X // f.IsCycleOn Set.univ}

omit [Fintype X] [DecidableEq X] in
theorem relabel {Y:Type*} (e:X≃Y) {f:Perm X} (h:f.IsCycleOn Set.univ) :
    (e.permCongr f).IsCycleOn Set.univ := by
  refine ⟨(e.permCongr f).bijective.bijOn_univ,?_⟩
  intro x _ y _
  obtain ⟨k,hk⟩:=h.2 (Set.mem_univ (e.symm x)) (Set.mem_univ (e.symm y))
  refine ⟨k,?_⟩
  change (e.permCongrHom f ^ k) x=y
  rw [←map_zpow]
  simpa using congrArg e hk

theorem count_spanning (h:0<Fintype.card X) :
    Fintype.card (Spanning X)=(Fintype.card X-1).factorial := by
  let k:=Fintype.card X-1
  have eq:Fintype.card X=k+1:=by dsimp [k];omega
  let e:=Fintype.equivFinOfCardEq eq
  let E:Spanning X ≃ TourSampling.Cycle k:=
    {toFun:=fun p=>⟨e.permCongr p.val,relabel e p.property⟩
     invFun:=fun p=>⟨e.symm.permCongr p.val,relabel e.symm p.property⟩
     left_inv:=fun p=>by apply Subtype.ext;ext x;simp
     right_inv:=fun p=>by apply Subtype.ext;ext x;simp}
  exact (Fintype.card_congr E).trans (TourSampling.number_cycles k)

def shortened (f:Perm X) (v:X) := swap v (f v)*f

omit [Fintype X] in
theorem fixed (f:Perm X) (v:X) : shortened f v v=v := by simp [shortened,Perm.mul_apply]

omit [Fintype X] in
theorem kept (f:Perm X) (v x:X) : shortened f v x≠v ↔ x≠v := by
  simpa only [fixed] using ((shortened f v).injective.ne_iff (x:=x) (y:=v))

def cut (f:Perm X) (v:X) : Perm {x:X // x≠v} :=
  (shortened f v).subtypePerm (kept f v)

theorem cut_spans (f:Perm X) (hf:f.IsCycleOn Set.univ) (v:X) :
    (cut f v).IsCycleOn Set.univ := by
  by_cases small:Fintype.card X≤2
  · have lt:Fintype.card {x:X // x≠v}<Fintype.card X:=Fintype.card_subtype_lt (x:=v) (by simp)
    letI := Fintype.card_le_one_iff_subsingleton.mp (show Fintype.card {x:X // x≠v}≤1 by omega)
    exact isCycleOn_of_subsingleton _ _
  · letI:=Fintype.one_lt_card_iff_nontrivial.mp (show 1<Fintype.card X by omega)
    have moves (x:X):f x≠x:=hf.apply_ne Set.nontrivial_univ (Set.mem_univ _)
    have long:f (f v)≠v:=by
      intro he
      have hc:f.IsCycleOn (univ:Finset X):=by simpa using hf
      have dv:= (hc.pow_apply_eq (mem_univ v) (n:=2)).mp (by simpa [pow_two,Perm.mul_apply] using he)
      rw [card_univ] at dv
      exact small (Nat.le_of_dvd (by decide) dv)
    have cyc:f.IsCycle:=isCycle_iff_exists_isCycleOn.mpr ⟨_,Set.nontrivial_univ,hf,by simp⟩
    have same:{x:X|shortened f v x≠x}={x:X|x≠v}:=by
      ext x
      change shortened f v x≠x ↔ x≠v
      rw [←mem_support,shortened,support_swap_mul_eq f v long]
      simp [mem_support,moves]
    have span:(shortened f v).IsCycleOn {x:X|x≠v}:=by
      rw [←same];exact (cyc.swap_mul (moves v) long).isCycleOn
    exact span.subtypePerm

abbrev Family (D:Finset X) (a:X→X) := {f:Spanning X // ∀x∉D,f.val x=a x}

private theorem bound_aux (N:ℕ) :
    ∀(X:Type u) [Fintype X] [DecidableEq X],Fintype.card X=N →
    ∀(D:Finset X) (a:X→X),0<D.card →
    Fintype.card (Family D a)≤(D.card-1).factorial := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro X _ _ hN D a pos
    classical
    by_cases full:D=univ
    · subst D
      simp only [card_univ] at pos ⊢
      exact (Fintype.card_subtype_le _).trans_eq (count_spanning pos)
    · by_cases empty:IsEmpty (Family D a)
      · letI:=empty;simp
      · obtain ⟨base⟩:=not_isEmpty_iff.mp empty
        obtain ⟨v,absent⟩:=not_forall.mp (fun h :∀x,x∈D=>full (eq_univ_of_forall h))
        let Y:={x:X // x≠v}
        let E:Finset Y:=univ.filter (fun x=>x.val∈D)
        have memE (x:Y):x∈E ↔ x.val∈D:=by simp [E]
        let b:Y→Y:=cut base.val.val v
        have common (f:Family D a):f.val.val v=base.val.val v:=(f.property v absent).trans (base.property v absent).symm
        let project (f:Family D a):Family E b:=
          ⟨⟨cut f.val.val v,cut_spans _ f.val.property _⟩,by
            intro x hx
            have out:x.val∉D:=fun h=>hx ((memE _).mpr h)
            apply Subtype.ext
            change swap v (f.val.val v) (f.val.val x.val)=swap v (base.val.val v) (base.val.val x.val)
            rw [common f,f.property _ out,base.property _ out]⟩
        have inj:Function.Injective project:=by
          intro f g eq
          apply Subtype.ext;apply Subtype.ext;apply Equiv.ext;intro x
          by_cases ex:x=v
          · subst x;exact (common f).trans (common g).symm
          · have e:=congrArg (fun z:Family E b=>(z.val.val ⟨x,ex⟩).val) eq
            change swap v (f.val.val v) (f.val.val x)=swap v (g.val.val v) (g.val.val x) at e
            rw [common f,common g] at e
            exact (swap v (base.val.val v)).injective e
        let Eeq : ↥E ≃ ↥D:=
          {toFun:=fun x=>⟨x.val.val,(memE _).mp x.property⟩
           invFun:=fun x=>⟨⟨x.val,fun e=>absent (e ▸ x.property)⟩,(memE _).mpr x.property⟩
           left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
        have same:E.card=D.card:=by simpa using Fintype.card_congr Eeq
        have lt:Fintype.card Y<N:=hN ▸ Fintype.card_subtype_lt (x:=v) (by simp)
        exact (Fintype.card_le_of_injective project inj).trans ((ih _ lt Y rfl E b (same ▸ pos)).trans_eq (by rw [same]))

theorem bound (D:Finset X) (a:X→X) (pos:0<D.card) :
    Fintype.card (Family D a)≤(D.card-1).factorial :=
  bound_aux _ X rfl D a pos

#print axioms relabel
#print axioms count_spanning
#print axioms cut_spans
#print axioms bound
end Paper7.CycleCompletion
