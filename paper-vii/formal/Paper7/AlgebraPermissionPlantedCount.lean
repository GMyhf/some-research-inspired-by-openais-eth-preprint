import Paper7.AlgebraPermissionPlantedCut

/-! The planted graph has exactly as many endpoint paths as its specified
core. Both bijection maps are actual successor permutations. -/
namespace Paper7.PermissionPlantedCount
open CycleCompletion PermissionPlantedOrder PermissionPlantedCut PermissionPathRelabel
open scoped Classical

variable {X U:Type} [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]
  (J:X→X→Prop) (s t:X) (h:Spanning U) (y:U)

noncomputable def insert_ (p:Endpoints J s t):Outer J s t h y := by
  refine ⟨order p.val s t h y p.property.1,rfl,?_⟩
  rintro (b|(x|j)) ne
  · cases b
    · exact rfl
    · exact (ne rfl).elim
  · change (∃q,next p.val s t h y (core x)=core q ∧ J x q) ∨ (x=t ∧ next p.val s t h y (core x)=trail (h.val y))
    by_cases eq:x=t
    · exact Or.inr ⟨eq,if_pos eq⟩
    · exact Or.inl ⟨p.val.val x,if_neg eq,p.property.2 x eq⟩
  · change if j=y then next p.val s t h y (trail j)=exit else next p.val s t h y (trail j)=trail (h.val j)
    split <;> simp_all [next]

noncomputable def equiv : Endpoints J s t≃Outer J s t h y where
  toFun:=insert_ J s t h y
  invFun:=path J s t h y
  left_inv p:=by
    apply Subtype.ext;apply Subtype.ext;apply Equiv.ext;intro x
    let f:=insert_ J s t h y p
    by_cases eq:x=t
    · subst x;exact (close J s t h y f).trans p.property.1.symm
    · have arc:= (actual J s t h y f x eq).1
      change next p.val s t h y (core x)=_ at arc
      simp only [next,if_neg eq] at arc
      exact Sum.inl.inj (Sum.inr.inj arc.symm)
  right_inv f:=by
    apply Subtype.ext;apply Subtype.ext;apply Equiv.ext
    rintro (b|(x|j))
    · cases b
      · exact (first J s t h y f).symm
      · exact f.property.1.symm
    · change next (path J s t h y f).val s t h y (core x)=_
      by_cases eq:x=t
      · subst x;simpa only [next,if_pos rfl] using (bridge J s t h y f).symm
      · exact (if_neg eq).trans (actual J s t h y f x eq).1.symm
    · exact (tail_ J s t h y f j).symm

#print axioms equiv
end Paper7.PermissionPlantedCount
