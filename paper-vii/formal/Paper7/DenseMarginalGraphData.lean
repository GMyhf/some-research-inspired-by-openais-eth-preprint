import Paper7.FinitePrecisionMarginals

/-! The original numeric graph stores one numbered incidence for
each port and one dense table in that vertex's own port order. -/
noncomputable section
namespace Paper7.DenseMarginalFile
open ProductContraction
open scoped BigOperators
structure Side (edges colors width : ℕ) where
  vertices : ℕ
  arity : Fin vertices → ℕ
  port : Fin edges ≃ (v : Fin vertices) × Fin (arity v)
  value : (v : Fin vertices) → (Fin (arity v) → Fin colors) → ℤ

namespace Side
variable {e q w : ℕ} (S : Side e q w)
def owner (j : Fin e) := (S.port j).1

private def fiber {V : Type} (d : V → ℕ) (v : V) :
    {z : (v : V) × Fin (d v) // z.1 = v} ≃ Fin (d v) where
  toFun | ⟨⟨_, j⟩, rfl⟩ => j
  invFun j := ⟨⟨v, j⟩, rfl⟩
  left_inv | ⟨⟨_,_⟩, rfl⟩ => rfl
  right_inv _ := rfl

def coord (v : Fin S.vertices) : Ports S.owner v ≃ Fin (S.arity v) :=
  (Equiv.subtypeEquiv S.port (fun _ => Iff.rfl)).trans (fiber S.arity v)

def rows (v : Fin S.vertices) : (Ports S.owner v → Fin q) ≃ (Fin (S.arity v) → Fin q) :=
  (S.coord v).arrowCongr (Equiv.refl _)

def tables : Tables S.owner (Fin q) ℤ := fun v x => S.value v (S.rows v x)

theorem total_eq (v : Fin S.vertices) : total (S.tables v) = total (S.value v) :=
  (S.rows v).sum_comp (S.value v)

theorem marginal_eq (j : Fin e) (a : Fin q) :
    portMarginal S.owner S.tables j a = marginal (S.value (S.owner j)) (S.port j).2 a := by
  let v := S.owner j
  let g := S.rows v
  let i : Ports S.owner v := ⟨j,rfl⟩
  have named : S.coord v i = (S.port j).2 := rfl
  have at_ (z : Ports S.owner v → Fin q) : g z (S.port j).2 = z i := by
    rw [← named]
    exact congrArg z ((S.coord v).symm_apply_apply i)
  let f := fun z : Fin (S.arity v) → Fin q => if z (S.port j).2 = a then S.value v z else 0
  change (∑ z, if z i = a then S.value v (g z) else 0) = ∑ z, f z
  rw [← g.sum_comp f]
  apply Finset.sum_congr rfl
  intro z _
  simp only [f, at_]

end Side
end Paper7.DenseMarginalFile
#print axioms Paper7.DenseMarginalFile.Side.marginal_eq
