import Paper7.PortPolynomial

/-! Copy tables turn occurrence wires into actual named-variable
assignments. The empty-fiber case retains both variable values. -/

namespace Paper7.WireCopies

open PortPolynomial
open scoped BigOperators Classical

variable {E V R : Type} [Fintype E] [Fintype V] [CommRing R]

noncomputable def table (owner : E → V) (U : V → Bool → R) (v : V)
    (x : Port owner v → Bool) : R := ∑ b : Bool, if ∀ e,x e=b then U v b else 0

theorem term (owner : E → V) (U : V → Bool → R) (y : E → Bool) (z : V → Bool) :
    (∏ v, if ∀ e : Port owner v,y e.val=z v then U v (z v) else 0)=
      if y=(fun e => z (owner e)) then ∏ v,U v (z v) else 0 := by
  by_cases he : y=(fun e => z (owner e))
  · subst y
    rw [if_pos rfl]
    apply Finset.prod_congr rfl
    intro v _
    apply if_pos
    intro e
    exact congrArg z e.property
  · rw [if_neg he]
    obtain ⟨e,he'⟩ := Function.ne_iff.mp he
    apply Finset.prod_eq_zero (Finset.mem_univ (owner e))
    apply if_neg
    intro h
    exact he' (h ⟨e,rfl⟩)

theorem expansion (owner : E → V) (U : V → Bool → R) (y : E → Bool) :
    (∏ v,table owner U v (fun e => y e.val))=
      ∑ z : V → Bool, if y=(fun e => z (owner e)) then ∏ v,U v (z v) else 0 := by
  simp only [table]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl (fun z _ => term owner U y z)

theorem contraction (owner : E → V) (U : V → Bool → R) (B : (E → Bool) → R) :
    (∑ y : E → Bool,(∏ v,table owner U v (fun e => y e.val))*B y)=
      ∑ z : V → Bool,(∏ v,U v (z v))*B (fun e => z (owner e)) := by
  simp_rw [expansion,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp [ite_mul]

#print axioms term
#print axioms expansion
#print axioms contraction

end Paper7.WireCopies
