import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! Cutting a compulsory closing edge preserves every spanning permutation.
The target type has exactly the closure convention of the CP131 endpoint
counter. The proof uses neither finiteness bounds nor a chosen tour. -/
namespace CP131.ForcedClosingArc

variable {V : Type*} (G : V → V → Prop) (s t : V)

theorem used (incoming : ∀ v, G v s ↔ v = t) (f : Equiv.Perm V)
    (allowed : ∀ v, G v (f v)) : f t = s := by
  obtain ⟨v, hv⟩ := f.surjective s
  have edge : G v s := hv ▸ allowed v
  exact ((incoming v).mp edge) ▸ hv

def equiv (incoming : ∀ v, G v s ↔ v = t) :
    {f : Equiv.Perm V // f.IsCycleOn Set.univ ∧ ∀ v, G v (f v)} ≃
      {p : {f : Equiv.Perm V // f.IsCycleOn Set.univ} //
        p.val t = s ∧ ∀ v, v ≠ t → G v (p.val v)} where
  toFun f := ⟨⟨f.val, f.property.1⟩, used G s t incoming f.val f.property.2,
    fun v _ => f.property.2 v⟩
  invFun p := ⟨p.val.val, p.val.property, fun v => by
    by_cases h : v = t
    · subst v
      rw [p.property.1]
      exact (incoming t).mpr rfl
    · exact p.property.2 v h⟩
  left_inv _ := rfl
  right_inv _ := rfl

end CP131.ForcedClosingArc

#print axioms CP131.ForcedClosingArc.used
#print axioms CP131.ForcedClosingArc.equiv
