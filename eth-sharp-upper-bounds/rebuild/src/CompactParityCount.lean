import ModIncidenceEval
import SparseMonomialSum

/-!
# Exact modular count through the compact total-order support sum

This is a denotational theorem about a parity query, not a complexity
claim: the coefficient sum on the right has yet to be implemented by
the original D1 local-file machine with the required bound.
-/
namespace SharpETH.Compact
open scoped BigOperators Polynomial
open Polynomial Paper7.MainDifferences ModDegree

noncomputable def coeffSumAdd (p l : ℕ) : Jet p l →+ Coeff p where
  toFun := coeffSum p l
  map_zero' := by simp [coeffSum, readJet]
  map_add' a b := by
    simp only [coeffSum, readJet, map_add, coeff_add]
    exact Finset.sum_add_distrib

variable {U : Type} [DecidableEq U] {w : ℕ}

noncomputable def listLift (terms : List (Finset U)) : MV U w :=
  (terms.map (fun S => ∏ v∈S, MvPolynomial.X v)).sum

def monomialCount (terms : List (Finset U)) (a : Finset U) : ℕ :=
  (terms.filter (fun S => decide (S⊆a))).length

theorem listLift_eval (terms : List (Finset U)) (a : Finset U) :
    MvPolynomial.eval (point a) (listLift (w:=w) terms) =
      (monomialCount terms a : Coeff w) := by
  induction terms with
  | nil => simp [listLift,monomialCount]
  | cons S terms ih =>
    have term : (∏ v∈S, (point a v : Coeff w)) = if S⊆a then 1 else 0 := by
      have hiff : (∀v∈S, v∈a) ↔ S⊆a := ⟨fun hh _ hv => hh _ hv,fun hh _ hv => hh hv⟩
      simp only [point,Finset.prod_boole,hiff]
    simp only [listLift,List.map_cons,List.sum_cons,map_add,map_prod,MvPolynomial.eval_X] at ih ⊢
    rw [ih,term]
    by_cases hh:S⊆a <;> simp [monomialCount,hh,add_comm]

theorem monomialDegree (S : Finset U) :
    (∏ v∈S, MvPolynomial.X v : MV U w).totalDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert v S hv ih =>
    rw [Finset.prod_insert hv, Finset.card_insert_of_notMem hv]
    apply (MvPolynomial.totalDegree_mul _ _).trans
    have hx : (MvPolynomial.X v : MV U w).totalDegree ≤ 1 := by
      simpa [MvPolynomial.X] using
        (MvPolynomial.totalDegree_monomial_le (Finsupp.single v (1:ℕ)) (1:Coeff w))
    omega

theorem listLift_degree (terms : List (Finset U)) (k : ℕ)
    (hk : ∀ S ∈ terms, S.card ≤ k) :
    (listLift (w:=w) terms).totalDegree ≤ k := by
  induction terms with
  | nil => simp [listLift]
  | cons S terms ih =>
    simp only [listLift,List.map_cons,List.sum_cons]
    apply (MvPolynomial.totalDegree_add _ _).trans
    exact max_le ((monomialDegree S).trans (hk _ (List.mem_cons_self)))
      (ih (fun R hR => hk R (List.mem_cons_of_mem _ hR)))

def localValue {V : Type} [DecidableEq V] [Fintype U]
    (var : U → V) (terms : List (Finset U)) (A : Finset V) : ℤ :=
  monomialCount terms (incidencePoint var A)

noncomputable def paritySystem {I : Type} [Fintype I]
    (terms : I → List (Finset U)) (d : ℕ) : MvPolynomial U (Jet w (d+1)) :=
  ∏ i, collapse (d+1) (trackMV d (listLift (w:=w) (terms i)))

theorem paritySystem_eval {I : Type} [Fintype I] (terms : I → List (Finset U))
    (d : ℕ) (A : Finset U) :
    MvPolynomial.eval (point A) (paritySystem (w:=w) terms d) =
      ∏ i, trackJet w d (monomialCount (terms i) A : ℤ) := by
  unfold paritySystem
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  have hpoint : (point A : U → Jet w (d+1)) =
      fun u => ringAt (d+1) (point A u : Coeff w) := by
    funext u
    by_cases hu : u ∈ A <;> simp [point, hu]
  rw [hpoint, eval_factor]
  simpa using listLift_eval (w:=w) (terms i) A

theorem paritySystem_degree {I : Type} [Fintype I] (terms : I → List (Finset U))
    (d k : ℕ) (hk : ∀ i S, S ∈ terms i → S.card ≤ k) :
    (paritySystem (w:=w) terms d).totalDegree ≤ k*(Fintype.card I + 2*d) :=
  product_incidence_degree _ _ _ (fun i => listLift_degree _ _ (hk i))

theorem compact_parity_count {I V : Type} [Fintype I] [Fintype V]
    [DecidableEq V] [Fintype U] (terms : I → List (Finset U))
    (var : U → V) (d k : ℕ) (hvars : Fintype.card V ≤ d) (hw : d+1 ≤ w)
    (hk : ∀ i S, S ∈ terms i → S.card ≤ k) :
    let K := k*(Fintype.card I + 2*d)
    let P := paritySystem (w:=w) terms d
    (reduceCoeff hw (coeffSum w (d+1)
      (∑ S ∈ (Finset.univ : Finset U).powerset.filter (fun t => t.card ≤ K),
        diff S (fun A => MvPolynomial.eval (point A) P) *
          (2 : Jet w (d+1))^(Fintype.card V - (S.image var).card)))).val
      = countEven (fun (A : Finset V) i => localValue var (terms i) A) := by
  dsimp only
  rw [← sparse_support_sum var _ _ (paritySystem_degree terms d k hk)]
  simp_rw [paritySystem_eval]
  have hp : (Finset.univ : Finset V).powerset = (Finset.univ : Finset (Finset V)) := by
    ext A
    simp
  rw [hp]
  change (reduceCoeff hw ((coeffSumAdd w (d+1))
    (∑ A : Finset V, ∏ i, trackJet w d (localValue var (terms i) A)))).val = _
  rw [map_sum]
  have ha : Fintype.card (Finset V) ≤ 2^d := by
    simp only [Fintype.card_finset]
    exact Nat.pow_le_pow_right (by decide) hvars
  exact exact_count_reduced d w hw (fun (A : Finset V) i => localValue var (terms i) A) ha

#print axioms coeffSumAdd
#print axioms listLift_eval
#print axioms listLift_degree
#print axioms paritySystem_eval
#print axioms paritySystem_degree
#print axioms compact_parity_count
end SharpETH.Compact

