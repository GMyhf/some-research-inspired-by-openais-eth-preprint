import CompactParityCount
import TestGroupFactor
import GroupedVariables

/-!
# Compact query count with both local sides exposed

This endpoint replaces the operation "read one global coefficient" by
its actual product of local signed sums, each querying only one
test's incidence list. No complexity claim follows from this equality.
-/
set_option maxHeartbeats 1000000
namespace SharpETH.Compact
open scoped BigOperators
open Paper7.MainDifferences

variable {U I : Type} [DecidableEq U] [DecidableEq I] [Fintype I]

omit [Fintype I] in
theorem monomialCount_local (bucket : U → I) (i : I)
    (terms : List (Finset U)) (A : Finset U)
    (h : ∀ S ∈ terms, ∀ u ∈ S, bucket u = i) :
    monomialCount terms A = monomialCount terms (blockSupport bucket A i) := by
  induction terms with
  | nil => rfl
  | cons S terms ih =>
    have heq : S ⊆ A ↔ S ⊆ blockSupport bucket A i := by
      constructor
      · intro hS u hu
        exact (mem_blockSupport ..).mpr ⟨hS hu, h S List.mem_cons_self u hu⟩
      · intro hS u hu
        exact ((mem_blockSupport ..).mp (hS hu)).1
    have ih' := ih (fun T ht => h T (List.mem_cons_of_mem S ht))
    have he : decide (S ⊆ A) = decide (S ⊆ blockSupport bucket A i) :=
      by
        by_cases hs : S ⊆ A
        · simp [hs, heq.mp hs]
        · have hneg : ¬ S ⊆ blockSupport bucket A i := fun h => hs (heq.mpr h)
          simp [hs,hneg]
    unfold monomialCount at ih' ⊢
    rw [List.filter_cons,List.filter_cons,he]
    split <;> simp [ih']

theorem test_product_local (p d : ℕ) (bucket : U → I)
    (terms : I → List (Finset U))
    (h : ∀ i S, S ∈ terms i → ∀ u ∈ S, bucket u = i) (E : Finset U) :
    diff E (fun A => MvPolynomial.eval (point A) (paritySystem (w:=p) terms d)) =
      ∏ i, diff (blockSupport bucket E i)
        (fun T => trackJet p d (monomialCount (terms i) T : ℤ)) := by
  calc
    _ = diff E (fun A =>
        ∏ i, trackJet p d (monomialCount (terms i) (blockSupport bucket A i) : ℤ)) := by
      congr 1
      funext A
      rw [paritySystem_eval]
      apply Finset.prod_congr rfl
      intro i _
      rw [← monomialCount_local bucket i (terms i) A (h i)]
    _ = _ := difference_partition (R := Jet p (d+1)) (T := I) (I := U)
      Finset.univ bucket E (fun j _ => Finset.mem_univ (bucket j))
      (fun i A => trackJet p d (monomialCount (terms i) A : ℤ))

theorem grouped_product {G R : Type} [Fintype G] [DecidableEq G] [CommMonoid R]
    (bucket : I → G) (f : I → R) :
    (∏ g, ∏ i ∈ blockSupport bucket Finset.univ g, f i) = ∏ i, f i := by
  rw [← Finset.prod_biUnion]
  · rw [blocks_partition]
  · intro a _ b _ hn
    exact Finset.disjoint_left.mpr fun i ha hb =>
      hn (((mem_blockSupport ..).mp ha).2.symm.trans ((mem_blockSupport ..).mp hb).2)

theorem compact_local_count {V G H : Type} [Fintype V] [Fintype U] [DecidableEq V]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (terms : I → List (Finset U)) (test : U → I) (var : U → V)
    (testGroup : I → G) (variableGroup : V → H)
    (d k p : ℕ) (hvars : Fintype.card V ≤ d) (hp : d+1 ≤ p)
    (hk : ∀ i S, S ∈ terms i → S.card ≤ k)
    (own : ∀ i S, S ∈ terms i → ∀ u ∈ S, test u = i) :
    let K := k*(Fintype.card I + 2*d)
    (reduceCoeff hp (coeffSum p (d+1)
      (∑ S ∈ (Finset.univ : Finset U).powerset.filter (fun t => t.card ≤ K),
        (∏ g, ∏ i ∈ blockSupport testGroup Finset.univ g,
          diff (blockSupport test S i)
            (fun T => trackJet p d (monomialCount (terms i) T : ℤ))) *
        (∏ h, (2 : Jet p (d+1))^((blockSupport variableGroup Finset.univ h).card -
          (blockSupport variableGroup (S.image var) h).card))))).val
      = countEven (fun (A : Finset V) i => localValue var (terms i) A) := by
  dsimp only
  have htest (S : Finset U) :
      (∏ g, ∏ i ∈ blockSupport testGroup Finset.univ g,
        diff (blockSupport test S i)
          (fun T => trackJet p d (monomialCount (terms i) T : ℤ))) =
      diff S (fun A => MvPolynomial.eval (point A) (paritySystem (w:=p) terms d)) := by
    rw [grouped_product, test_product_local p d test terms own S]
  have hvar (S : Finset U) :
      (∏ h, (2 : Jet p (d+1))^((blockSupport variableGroup Finset.univ h).card -
        (blockSupport variableGroup (S.image var) h).card)) =
      (2 : Jet p (d+1))^(Fintype.card V-(S.image var).card) := by
    rw [grouped_variable_weight _ _ _ (Finset.subset_univ _), Finset.card_univ]
  simp_rw [htest, hvar]
  exact compact_parity_count terms var d k hvars hp hk

#print axioms monomialCount_local
#print axioms test_product_local
#print axioms grouped_product
#print axioms compact_local_count
end SharpETH.Compact


