import Paper7.AlgebraCycleCompletion

/-! A feasible family attains the complete factorial budget.
The inverse splice exists for every destination and smaller cycle
by bijectivity between equally large finite sets. -/

namespace Paper7.CycleCompletion
open Equiv Equiv.Perm Finset
open scoped Classical BigOperators
universe u
variable {X:Type u} [Fintype X] [DecidableEq X]
abbrev Except (v:X):={x:X // x≠v}

theorem except_size (v:X) : Fintype.card (Except v)=Fintype.card X-1 := by
  classical
  change Fintype.card {x:X // ¬x=v}=_
  rw [Fintype.card_subtype_compl];simp

def remove (v:X) (h:2≤Fintype.card X) (f:Spanning X) : Except v × Spanning (Except v) := by
  letI:=Fintype.one_lt_card_iff_nontrivial.mp (show 1<Fintype.card X by omega)
  exact (⟨f.val v,f.property.apply_ne Set.nontrivial_univ (Set.mem_univ _)⟩,⟨cut f.val v,cut_spans _ f.property _⟩)

theorem remove_bijective (v:X) (h:2≤Fintype.card X) : Function.Bijective (remove v h) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro f g e
    have dest:f.val v=g.val v:=congrArg (fun z:Except v × Spanning (Except v)=>z.1.val) e
    apply Subtype.ext;apply Equiv.ext;intro x
    by_cases hx:x=v
    · subst x;exact dest
    · have eg:=congrArg (fun z:Except v × Spanning (Except v)=>(z.2.val ⟨x,hx⟩).val) e
      change swap v (f.val v) (f.val x)=swap v (g.val v) (g.val x) at eg
      rw [dest] at eg;exact (swap v (g.val v)).injective eg
  · have sizes:=except_size v
    rw [count_spanning (by omega),Fintype.card_prod,count_spanning (by omega),sizes]
    exact (show (Fintype.card X-1).factorial=_ by
      conv_lhs => rw [show Fintype.card X-1=(Fintype.card X-1-1)+1 by omega,Nat.factorial_succ]
      congr 1;omega)

private theorem exact_aux (N:ℕ) :
    ∀(X:Type u) [Fintype X] [DecidableEq X],Fintype.card X=N →
    ∀(D:Finset X) (a:X→X),0<D.card → Nonempty (Family D a) →
    Fintype.card (Family D a)=(D.card-1).factorial := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro X _ _ hN D a pos ⟨base⟩
    classical
    by_cases full:D=univ
    · subst D
      have all: Function.Bijective (Subtype.val:Family (univ:Finset X) a→Spanning X):=
        ⟨Subtype.val_injective,fun f=>⟨⟨f,by simp⟩,rfl⟩⟩
      rw [Fintype.card_of_bijective all,card_univ,count_spanning (by simpa using pos)]
    · obtain ⟨v,absent⟩:=not_forall.mp (fun h :∀x,x∈D=>full (eq_univ_of_forall h))
      let Y:=Except v
      let E:Finset Y:=univ.filter (fun x=>x.val∈D)
      have memE (x:Y):x∈E ↔ x.val∈D:=by simp [E]
      let b:Y→Y:=cut base.val.val v
      let eqD : ↥E ≃ ↥D:=
        {toFun:=fun x=>⟨x.val.val,(memE _).mp x.property⟩
         invFun:=fun x=>⟨⟨x.val,fun e=>absent (e ▸ x.property)⟩,(memE _).mpr x.property⟩
         left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
      have same:E.card=D.card:=by simpa using Fintype.card_congr eqD
      have large:2≤Fintype.card X:=by
        have dt:=card_lt_card (ssubset_univ_iff.mpr full)
        rw [card_univ] at dt;omega
      let w:Except v:=(remove v large base.val).1
      let restore (g:Family E b) : Spanning X := ((remove_bijective v large).surjective (w,g.val)).choose
      have pair (g:Family E b):remove v large (restore g)=(w,g.val):=((remove_bijective v large).surjective _).choose_spec
      have dest (g:Family E b):(restore g).val v=base.val.val v:=congrArg (fun z:Except v×Spanning (Except v)=>z.1.val) (pair g)
      have cutEq (g:Family E b) (x:Y):swap v ((restore g).val v) ((restore g).val x.val)=(g.val.val x).val:=
        congrArg (fun z:Except v×Spanning (Except v)=>(z.2.val x).val) (pair g)
      let extend (g:Family E b):Family D a:=⟨restore g,by
        intro x out
        by_cases hv:x=v
        · subst x;exact (dest g).trans (base.property _ out)
        · let y:Y:=⟨x,hv⟩
          have gy:=g.property y (fun h=>out ((memE y).mp h))
          have eq:=congrArg Subtype.val gy
          change (g.val.val y).val=swap v (base.val.val v) (base.val.val x) at eq
          have ce:=(cutEq g y).trans eq
          rw [dest] at ce
          exact ((swap v (base.val.val v)).injective ce).trans (base.property _ out)⟩
      have inj:Function.Injective extend:=by
        intro f g e
        have u:restore f=restore g:=congrArg Subtype.val e
        have both:((w,f.val):Except v × Spanning Y)=(w,g.val):=(pair f).symm.trans ((congrArg (remove v large) u).trans (pair g))
        exact Subtype.ext (congrArg Prod.snd both)
      let el:Family E b:=⟨⟨cut base.val.val v,cut_spans _ base.val.property _⟩,fun _ _=>rfl⟩
      have lt:Fintype.card Y<N:=hN ▸ Fintype.card_subtype_lt (x:=v) (by simp)
      have eq:=(ih _ lt Y rfl E b (same ▸ pos) ⟨el⟩).trans (congrArg (fun t=>(t-1).factorial) same)
      exact le_antisymm (bound D a pos) (eq ▸ Fintype.card_le_of_injective extend inj)

theorem exact_count (D:Finset X) (a:X→X) (pos:0<D.card) (feasible:Nonempty (Family D a)) :
    Fintype.card (Family D a)=(D.card-1).factorial :=
  exact_aux _ X rfl D a pos feasible

#print axioms except_size
#print axioms remove_bijective
#print axioms exact_count
end Paper7.CycleCompletion
