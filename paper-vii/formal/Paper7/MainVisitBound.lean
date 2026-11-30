import Paper7.MainReconstruction
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Exact cardinality of all touched/deleted corrections and the aggregate
two-pass vector bound. Local coordinate bounds can vary with the Hermite node. -/

namespace Paper7.MainVisits
open scoped BigOperators Polynomial
open Polynomial MainGroups MainMeasurements MainScan MainReconstruction

variable {V F R T : Type} [Fintype V] [DecidableEq V] [Fintype F] [CommRing R] [Algebra ℚ R]
variable {I : F→Type} [Fintype T]

def corrections (n q : ℕ) := ∑ j∈Finset.range (min n q+1), n.choose j*2^j

theorem correction_count (V : Type) [Fintype V] [DecidableEq V] (q : ℕ) :
    (∑ E∈Finset.univ.filter (fun E : Finset V => E.card≤q), 2^E.card) = corrections (Fintype.card V) q := by
  classical
  let touched := Finset.univ.filter (fun E : Finset V => E.card≤q)
  let ns := Finset.range (min (Fintype.card V) q+1)
  have inRange (E : Finset V) (he : E∈touched) : E.card∈ns := by
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min (Finset.card_le_univ E) (Finset.mem_filter.mp he).2))
  have fiber {j : ℕ} (hj : j∈ns) : touched.filter (fun E => E.card=j)=Finset.univ.powersetCard j := by
    have hjq : j≤q := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans (min_le_right _ _)
    ext E
    simp only [touched,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_powersetCard,Finset.subset_univ]
    exact ⟨And.right,fun h => ⟨h.le.trans hjq,h⟩⟩
  change ∑ E∈touched, 2^E.card=_
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := ns) inRange]
  apply Finset.sum_congr rfl
  intro j hj
  rw [fiber hj]
  calc
    _ = ∑ _E∈(Finset.univ : Finset V).powersetCard j, 2^j := by
      apply Finset.sum_congr rfl
      intro E he
      rw [(Finset.mem_powersetCard.mp he).2]
    _ = _ := by simp

noncomputable def nodeVisits (L : Layout V F) (q : ℕ) (row : (Σ f,I f)→V→ℚ[X]) (t : ℚ)
    (φ : (f:F)→MvPolynomial (I f) R) (weight : V→Bool→R) :=
  ∑ E∈Finset.univ.filter (fun E : Finset V => E.card≤q), ∑ D∈E.powerset, ∑ y,
    (tupleScan L.order (measure L.C L.D L.norm) (fixed L E) (jetGroup L (q+1) row t φ weight (E \ D)) y).2

theorem node_visits (L : Layout V F) (q : ℕ) (row : (Σ f,I f)→V→ℚ[X]) (t : ℚ)
    (φ : (f:F)→MvPolynomial (I f) R) (weight : V→Bool→R) :
    nodeVisits L q row t φ weight ≤ corrections (Fintype.card V) q*
      ((2*L.D+1)^(∑g,L.count g)*(2*∑g, 2^(L.size g))) := by
  let B := (2*L.D+1)^(∑g,L.count g)*(2*∑g, 2^(L.size g))
  calc
    _ ≤ ∑ E∈Finset.univ.filter (fun E : Finset V => E.card≤q), ∑ _D∈E.powerset, B := by
      apply Finset.sum_le_sum
      intro E _
      apply Finset.sum_le_sum
      intro D _
      simpa only [B,Fintype.card_fin] using vector_visits L.C L.D L.norm L.order (fixed L E)
        (jetGroup L (q+1) row t φ weight (E \ D))
    _ = (∑ E∈Finset.univ.filter (fun E : Finset V => E.card≤q), 2^E.card)*B := by
      simp [Finset.sum_mul]
    _ = _ := by rw [correction_count]

theorem total_visits (L : T→Layout V F) (points : T→ℚ) (q r C D s : ℕ)
    (groups : ∀ k,(L k).ng≤r) (rows : ∀k,(∑g,(L k).count g)≤C)
    (rowNorm : ∀k,(L k).D≤D) (sizes : ∀k g,(L k).size g≤s)
    (row : (Σ f,I f)→V→ℚ[X]) (φ : (f:F)→MvPolynomial (I f) R) (weight : V→Bool→R) :
    (∑ k, nodeVisits (L k) q row (points k) φ weight) ≤
      2*Fintype.card T*r*corrections (Fintype.card V) q*(2*D+1)^C*2^s := by
  let B := corrections (Fintype.card V) q*((2*D+1)^C*(2*(r*2^s)))
  have localCap k : nodeVisits (L k) q row (points k) φ weight≤B := by
    apply (node_visits _ _ _ _ _ _).trans
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul
    · exact (Nat.pow_le_pow_left (by have := rowNorm k; omega) _).trans
        (Nat.pow_le_pow_right (by omega) (rows k))
    · apply Nat.mul_le_mul_left
      calc
        _ ≤ ∑ _g : Fin ((L k).ng), 2^s := Finset.sum_le_sum (fun g _ => Nat.pow_le_pow_right (by decide) (sizes k g))
        _ = (L k).ng*2^s := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (groups k)
  calc
    _ ≤ ∑ _k:T, B := Finset.sum_le_sum (fun k _ => localCap k)
    _ = _ := by simp [B]; ring

end Paper7.MainVisits

#print axioms Paper7.MainVisits.correction_count
#print axioms Paper7.MainVisits.total_visits
