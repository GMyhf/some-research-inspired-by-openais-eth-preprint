import Paper7.DegreeThreeBaseGraph
import Paper7.DegreeThreeXorStructure

/-! Literal endpoint classification. The only initial parallel edges
are the two distinct named choices at a variable's first vertex. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Base
open Equiv
open scoped Classical
variable {n m:ℕ}

theorem altSource_injective:Function.Injective altSource:=by decide
theorem alt_not_last:∀k,altSource k≠5:=by decide
theorem alt_distinct:∀k,altTarget k≠clauseNext 0 (altSource k):=by decide

theorem extraSource_injective:Function.Injective (@extraSource n m):=by
  rintro (v|⟨c,i⟩) (w|⟨d,j⟩) h
  · exact congrArg Sum.inl (Prod.mk.inj (Sum.inl.inj h)).1
  · cases h
  · cases h
  · have pair:=Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))
    exact congrArg Sum.inr (Prod.ext pair.1 (altSource_injective pair.2))

theorem extra_parallel (e:Extra n m)
    (same:next (fun _=>0) (extraSource e)=extraTarget e):∃v,e=.inl v:=by
  rcases e with v|⟨c,i⟩
  · exact ⟨v,rfl⟩
  · change next (fun _=>0) (clause c (altSource i))=clause c (altTarget i) at same
    rw [clause_at _ c _ (alt_not_last i)] at same
    have eq:clauseNext 0 (altSource i)=altTarget i:=
      (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj same))).2
    exact False.elim (alt_distinct i eq.symm)

theorem parallel_cases (e f:Edge n m)
    (hs:(graph n m).src e=(graph n m).src f)
    (hd:(graph n m).dst e=(graph n m).dst f):
    e=f ∨ ∃v,(e=.inl (variable_ v 0) ∧ f=.inr (.inl v)) ∨
      (f=.inl (variable_ v 0) ∧ e=.inr (.inl v)):=by
  rcases e with v|e <;>rcases f with w|f
  · exact .inl (congrArg Sum.inl hs)
  · change v=extraSource f at hs
    change next (fun _=>0) v=extraTarget f at hd
    rw [hs] at hd
    obtain ⟨u,rfl⟩:=extra_parallel f hd
    exact .inr ⟨u,.inl ⟨congrArg Sum.inl hs,rfl⟩⟩
  · change extraSource e=w at hs
    change extraTarget e=next (fun _=>0) w at hd
    rw [←hs] at hd
    obtain ⟨u,rfl⟩:=extra_parallel e hd.symm
    exact .inr ⟨u,.inr ⟨congrArg Sum.inl hs.symm,rfl⟩⟩
  · exact .inl (congrArg Sum.inr (extraSource_injective hs))

theorem outgoing (t:(graph n m).Tour) (v:Vertex n m):
    t.next v=next (fun _=>0) v ∨
      ∃e:Extra n m,extraSource e=v ∧ t.next v=extraTarget e:=by
  have hs:=t.source v
  have hd:=t.target v
  rcases eq:t.edge v with w|e
  · rw [eq] at hs hd
    change w=v at hs
    subst w
    exact .inl hd.symm
  · rw [eq] at hs hd
    exact .inr ⟨e,hs,hd.symm⟩

theorem incoming (t:(graph n m).Tour) (u v:Vertex n m)
    (base:next (fun _=>0) u=v):
    t.next.symm v=u ∨
      ∃e:Extra n m,extraTarget e=v ∧ t.next.symm v=extraSource e:=by
  have hs:=t.source (t.next.symm v)
  have hd:=t.target (t.next.symm v)
  rw [apply_symm_apply] at hd
  rcases eq:t.edge (t.next.symm v) with w|e
  · rw [eq] at hs hd
    change w=t.next.symm v at hs
    change next (fun _=>0) w=v at hd
    exact .inl (hs.symm.trans ((next (fun _=>0)).injective (hd.trans base.symm)))
  · rw [eq] at hs hd
    exact .inr ⟨e,hd,hs.symm⟩

end Paper7.DegreeThreeHamiltonian.Base
#print axioms Paper7.DegreeThreeHamiltonian.Base.parallel_cases
