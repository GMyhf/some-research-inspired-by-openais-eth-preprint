import BinaryCodeConstruct
import RankedBinaryGreedy
import BinaryGreedyFull

namespace ETHSharpOuter.BinaryCode
open ETHSharpOuter.BinaryTanner ETHSharpOuter.Greedy ETHSharpOuter.BinaryCodeParams
open ETHSharpOuter.BinaryGreedyRank

def rankedNext {X : Type*} {m p : ℕ} (h : 0<(2*m)^p)
    (vs : X → Fin m → Bool) (sat : ℕ) (F : Finset X) : Finset X :=
  let q j := sat + residualScore F vs (trialAt m p h j)
  let best := (selectAll q ((2*m)^p)).1
  F.filter (fun x => rowPass (vs x) (trialAt m p h best))

def rankedResidual {X : Type*} {m p : ℕ} (h : 0<(2*m)^p)
    (vs : X → Fin m → Bool) (sat : ℕ) (F : Finset X) : ℕ → Finset X
  | 0 => F
  | k+1 => rankedNext h vs sat (rankedResidual h vs sat F k)

theorem rankProgress {X : Type*} {m p : ℕ} (h : 0<(2*m)^p) (pp : 0<p)
    (vs : X → Fin m → Bool) (sat : ℕ) (F : Finset X)
    (large : ∀ x ∈ F, m ≤ p * Fintype.card {i : Fin m // vs x i = true}) :
    4*(rankedNext h vs sat F).card ≤ 3*F.card := by
  classical
  let rows : List (Trial m p) := Finset.univ.toList
  let first := trialAt m p h 0
  have complete (a : Trial m p) : a ∈ first :: rows :=
    List.mem_cons.mpr (Or.inr (Finset.mem_toList.mpr (Finset.mem_univ _)))
  let score := residualScore (p:=p) F vs
  let r := firstMin (fun a => sat + score a) first rows
  have bound := binary_greedy_progress F vs pp large sat first rows complete
  let q j := sat + score (trialAt m p h j)
  let t := trialAt m p h (selectAll q ((2*m)^p)).1
  obtain ⟨j,hj,hr⟩ := trialAt_covers m p h r
  have hq := selectAll_min q ((2*m)^p) h j hj
  change sat + score t ≤ sat + score (trialAt m p h j) at hq
  rw [hr] at hq
  have ht : score t ≤ score r := Nat.le_of_add_le_add_left hq
  have hc : (rankedNext h vs sat F).card = score t := by
    unfold score residualScore
    rw [← Finset.sum_filter]
    simp [rankedNext,t,q,score]
  rw [hc]
  exact (Nat.mul_le_mul_left 4 ht).trans bound

theorem ranked_code_eliminates {X : Type*} (n m B : ℕ) (hn : 0<n) (hm : 0<m) (hB : 0<B)
    (residual : Finset X) (vs : X → Fin m → Bool) (sat : ℕ)
    (h : 0<(2*m)^(distanceDenom m B)) (hb : residual.card ≤ 2^n)
    (initial : ∀ x ∈ residual, IsCodeword (positiveRows m B hm hB) (vs x) ∧ vs x ≠ zeroWord) :
    rankedResidual h vs sat residual (3*n) = ∅ := by
  let F := rankedResidual h vs sat residual
  have sub : ∀ k, F k ⊆ residual := by
    intro k
    induction k with
    | zero => exact Finset.Subset.refl _
    | succ k ih => exact (Finset.filter_subset _ _).trans ih
  apply Finset.card_eq_zero.mp
  change (F (3*n)).card = 0
  apply eliminate_after_three_rounds_per_variable n hn (fun k => (F k).card) hb
  intro k _
  apply rankProgress h (distanceDenom_pos m hB)
  intro x hx
  obtain ⟨a,b⟩ := initial x (sub k hx)
  have out := positiveRows_distance m B hm hB (vs x) a b
  simpa only [BinaryTanner.weight,BinaryTanner.support,Fintype.card_subtype] using out
#print axioms rankProgress
#print axioms ranked_code_eliminates
end ETHSharpOuter.BinaryCode
