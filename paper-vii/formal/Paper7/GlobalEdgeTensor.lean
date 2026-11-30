import Paper7.GlobalEdgeLabels
import Mathlib.Algebra.MvPolynomial.Basic

/-! The literal GB2 state sum on independently weighted vertex tuples.
Its one-variable-per-vertex coefficient array is the full tensor product
of the independent identity wires, over the chosen coefficient ring. -/
namespace Paper7.GlobalEdge
open Finset MvPolynomial
open scoped BigOperators Classical
variable {V E R : Type} [Fintype V] [CommRing R]
variable (p : E → Bool → V) (q : ℕ)

noncomputable def word (a : Tuples p q) : Raw p q →₀ ℕ :=
  ∑v,Finsupp.single ⟨v,a v⟩ 1

theorem word_apply (a : Tuples p q) (v : V) (z : Local p q v) :
    word p q a ⟨v,z⟩ = if a v=z then 1 else 0 := by
  simp only [word,Finsupp.finset_sum_apply,Finsupp.single_apply]
  rw [sum_eq_single v]
  · simp
  · intro u _ ne
    exact if_neg (fun h => ne (congrArg Sigma.fst h))
  · simp

theorem word_injective : Function.Injective (word p q) := by
  intro a b h
  funext v
  have hv := DFunLike.congr_fun h ⟨v,a v⟩
  rw [word_apply,word_apply,if_pos rfl] at hv
  by_contra ne
  rw [if_neg (Ne.symm ne)] at hv
  contradiction

noncomputable def term (a : Tuples p q) : MvPolynomial (Raw p q) R := ∏v,X ⟨v,a v⟩

theorem term_monomial (a : Tuples p q) : term (R:=R) p q a=monomial (word p q a) 1 := by
  have h (S : Finset V) :
      (∏v∈S,X ⟨v,a v⟩ : MvPolynomial (Raw p q) R)=
      monomial (∑v∈S,Finsupp.single ⟨v,a v⟩ 1) 1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert v S hv ih =>
      rw [prod_insert hv,sum_insert hv,ih,
        show (X ⟨v,a v⟩ : MvPolynomial (Raw p q) R)=monomial (Finsupp.single ⟨v,a v⟩ 1) 1 from rfl,
        monomial_mul,one_mul]
  exact h univ

variable [Fintype E]

noncomputable def stateSum : MvPolynomial (Raw p q) R :=
  ∑σ : Global (E:=E) q,term p q (locals p q (diagonal q σ))

theorem stateSum_value (W : Raw p q → R) :
    eval W (stateSum p q) = ∑σ : Global (E:=E) q,∏v,W ⟨v,locals p q (diagonal q σ) v⟩ := by
  simp [stateSum,term]

theorem slot_coefficient (x : Half (E:=E) q) :
    coeff (word p q (locals p q x)) (stateSum (R:=R) p q) = if consistent q x then 1 else 0 := by
  rw [stateSum,coeff_sum]
  simp_rw [term_monomial,coeff_monomial,(word_injective p q).eq_iff,(local_injective p q).eq_iff]
  by_cases h : consistent q x
  · rw [if_pos h]
    rw [← (consistent_iff q x).mp h]
    simp [(diagonal_injective q).eq_iff]
  · rw [if_neg h]
    apply sum_eq_zero
    intro σ _
    apply if_neg
    intro eq
    apply h
    rw [←eq]
    exact consistent_diagonal q σ

theorem wire_indicator (x : Half (E:=E) q) :
    EuclideanCuts.wireTensor (K:=R) (fun _ : E => q) x = if consistent q x then 1 else 0 := by
  by_cases h : consistent q x
  · rw [if_pos h]
    apply prod_eq_one
    intro e _
    exact if_pos (h e)
  · rw [if_neg h]
    obtain ⟨e,he⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ e) (if_neg he)

theorem independent_wires :
    (fun x : Half (E:=E) q => coeff (word p q (locals p q x)) (stateSum (R:=R) p q)) =
      EuclideanCuts.wireTensor (fun _ : E => q) := by
  funext x
  rw [slot_coefficient,wire_indicator]

#print axioms slot_coefficient
#print axioms independent_wires
end Paper7.GlobalEdge
