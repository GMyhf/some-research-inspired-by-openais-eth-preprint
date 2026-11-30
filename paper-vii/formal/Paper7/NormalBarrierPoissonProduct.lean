import Paper7.NormalBarrierPoissonConditioning
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! The independent product is a normalized probability law, not only
a formal collection of finite weights. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessPoisson

open Finset
open scoped BigOperators NNReal Classical

theorem joint_fin_normalized (r : ℝ≥0) (n : ℕ) :
    HasSum (joint r : (Fin n→ℕ)→ℝ) 1 := by
  induction n with
  | zero=>
    letI : Fintype (Fin 0→ℕ) := Fintype.ofFinite _
    simpa [joint] using hasSum_fintype (joint r : (Fin 0→ℕ)→ℝ)
  | succ n ih=>
    have prod : HasSum (fun x : ℕ×(Fin n→ℕ)=>mass r x.1*joint r x.2) 1 := by
      simpa only [mul_one] using (normalized r).mul ih
        ((normalized r).summable.mul_of_nonneg ih.summable (fun k=>nonnegative r k)
          (fun m=>joint_nonnegative r m))
    apply (Fin.consEquiv (fun _ : Fin (n+1)=>ℕ)).hasSum_iff.mp
    change HasSum (fun x : ℕ×(Fin n→ℕ)=>joint r (Fin.cons x.1 x.2)) 1
    simpa only [joint,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ] using prod

theorem joint_normalized {J : Type} [Fintype J] (r : ℝ≥0) :
    HasSum (joint r : (J→ℕ)→ℝ) 1 := by
  let e : (Fin (Fintype.card J)→ℕ)≃(J→ℕ) :=
    Equiv.arrowCongr (Fintype.equivFin J).symm (Equiv.refl ℕ)
  apply e.hasSum_iff.mp
  have equal : (joint r : (J→ℕ)→ℝ) ∘ e=(joint r : (Fin (Fintype.card J)→ℕ)→ℝ) := by
    funext m
    change (∏j : J,mass r (m ((Fintype.equivFin J) j)))=∏j : Fin (Fintype.card J),mass r (m j)
    exact (Fintype.equivFin J).prod_comp (fun j=>mass r (m j))
  rw [equal]
  exact joint_fin_normalized r _

#print axioms joint_normalized

end Paper7.NormalBarrier.WitnessPoisson
end
