import Paper7.AlgebraBalancedBorder

/-! Coefficients of the genuine formal independent-edge state sum, over every
field and with independent, nonuniform edge alphabets. -/

namespace Paper7.BalancedFactors

open Finset MvPolynomial EuclideanCuts
open scoped BigOperators

variable {V E K : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Field K]

noncomputable def graphPolynomial (p : E → Bool → V) (q : E → ℕ) : Poly (SlotVar p q) K :=
  ∑ a : (e : E) → Fin (q e), ∏ v : V, X (chosen p q (fun e _ => a e) v)

omit [Fintype E] [DecidableEq E] in
theorem mono_selection (s : V ↪ SlotVar (E:=E) (V:=V) p q) (U : Finset V) :
    monomial (selection s U) (1:K)=∏v ∈ U,X (s v) := by
  classical
  rw [selection_sum]
  induction U using Finset.induction_on with
  | empty => simp
  | @insert v U hv ih => rw [sum_insert hv,prod_insert hv,monomial_single_add,pow_one,ih]

omit [DecidableEq E] in
theorem selections_injective (p : E → Bool → V) (q : E → ℕ) :
    Function.Injective (fun x : Labels q => selection (chosen p q x) univ) := by
  classical
  intro x y h
  have same (v : V) : chosen p q x v=chosen p q y v := by
    have hit : chosen p q x v ∈ Set.range (chosen p q y) := by
      by_contra hn
      have hh := DFunLike.congr_fun h (chosen p q x v)
      simp only [selection,Finsupp.embDomain_apply,Finsupp.embDomain_notin_range _ _ _ hn,
        indicator_apply,mem_univ,if_true,Nat.one_ne_zero] at hh
    obtain ⟨v',hh⟩ := hit
    have hv : v'=v := congrArg Sigma.fst hh
    subst v'; exact hh.symm
  funext e b
  have hl := Sigma.mk.inj (same (p e b))
  have ha : (fun i t (_ : p i t=p e b) => x i t)=(fun i t (_ : p i t=p e b) => y i t) := eq_of_heq hl.2
  exact congrFun (congrFun (congrFun ha e) b) rfl

/-- Every coefficient choice corresponds to exactly one global assignment if
all paired half-edge labels agree; an inconsistent choice has coefficient zero. -/
theorem graph_coefficients (p : E → Bool → V) (q : E → ℕ) :
    coefficients (Fintype.card V) (graphPolynomial p q : Poly _ K) ∘ slotIndex p q=wireTensor q := by
  classical
  funext x
  change coeff (selection (chosen p q x) univ) (∑ a : (e:E) → Fin (q e),
    ∏ v : V,X (chosen p q (fun e _ => a e) v)) = wireTensor q x
  simp_rw [← mono_selection (K:=K) _ univ,coeff_sum,coeff_monomial]
  have hi := selections_injective p q
  have he (a : (e:E) → Fin (q e)) : selection (chosen p q (fun e _ => a e)) univ=
      selection (chosen p q x) univ ↔ (fun e _ => a e)=x := hi.eq_iff
  simp only [he]
  by_cases h : ∀ e,x e false=x e true
  · let a (e : E) := x e false
    have ha : (fun e (_ : Bool) => a e)=x := by funext e b; cases b <;> simp [a,h]
    have he' (a' : (e:E) → Fin (q e)) : (fun e (_ : Bool) => a' e)=x ↔ a'=a := by
      constructor
      · intro hh;funext e; exact congrFun (congrFun hh e) false
      · rintro rfl;exact ha
    simp [he',wireTensor,h]
  · obtain ⟨e,bad⟩ := not_forall.mp h
    have hz (a : (e:E)→Fin (q e)) : (fun e (_ : Bool) => a e)≠x := by
      intro hh
      exact bad ((congrFun (congrFun hh e) false).symm.trans (congrFun (congrFun hh e) true))
    simp only [hz,if_false,sum_const_zero,wireTensor]
    symm; apply Finset.prod_eq_zero (Finset.mem_univ e); simp [bad]

/-- Any degree-component border computation of the original graph polynomial
therefore supplies a genuine fixed border sum for the entire independent-wire tensor. -/
theorem graph_border (p : E → Bool → V) (q : E → ℕ) (hq : ∀ e,1≤q e) (hd : 2≤Fintype.card V)
    (N : ℕ) (hT : Border (outputs (SlotVar p q) K (Fintype.card V) N)
      (coefficients (Fintype.card V) (graphPolynomial p q))) :
    Border (sumClass p q (fun U : eligible V (Fintype.card V) => color U.1) (fun _ => N))
      (wireTensor q : Tensor q K) := by
  rw [← graph_coefficients p q]
  exact circuit_border p q hq hd N _ hT

#print axioms graph_coefficients
#print axioms graph_border

end Paper7.BalancedFactors
