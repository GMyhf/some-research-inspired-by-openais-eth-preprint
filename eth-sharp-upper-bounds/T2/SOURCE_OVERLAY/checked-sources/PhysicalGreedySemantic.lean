import PhysicalGreedyScoredRounds
import RankedCodeGreedy

namespace ETHSharpOuter.PhysicalGreedy.Rounds
open Paper7 Paper7.NativeDfsControl
open Paper7.NativeDfsControl.Files
open Paper7.NativeDfsLeaf.MaskFile (mask)
open ETHSharpOuter.PhysicalGreedy ETHSharpOuter.BinaryGreedyRank ETHSharpOuter.BinaryCode
open ETHSharpOuter.BinaryTanner ETHSharpOuter.Greedy ETHSharpOuter.BinaryCodeParams

theorem cached_suffix (query : ℕ → ℕ) (top k j : ℕ) :
    cachedSelect query k j (bestAfter query top j) = bestAfter query top (j+k) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    have step : cachedStep query (bestAfter query top j) j = bestAfter query top (j+1) := by
      by_cases q : query j < (bestAfter query top j).2
      · simp only [cachedStep,if_neg (Nat.not_le.mpr q),bestAfter,if_pos q]
      · simp only [cachedStep,if_pos (Nat.le_of_not_gt q),bestAfter,if_neg q]
    rw [cachedSelect,step,ih]
    congr 1
    omega

theorem same_winner (query : ℕ → ℕ) (top N : ℕ) (hN : 0<N) (q0 : query 0<top) :
    bestAfter query top N = selectAll query N := by
  have first : bestAfter query top 1 = (0,query 0) := by simp [bestAfter,q0]
  unfold selectAll
  rw [←first,cached_suffix,show 1+(N-1)=N by omega]

def semanticScore {X : Type*} {m p : ℕ} (h : 0<(2*m)^p)
    (vs : X → Fin m → Bool) (sat : ℕ) (initial : Finset X) (j i : ℕ) : ℕ :=
  sat + residualScore (rankedResidual h vs sat initial j) vs (trialAt m p h i)

def mathematicalWinners {X : Type*} {m p : ℕ} (h : 0<(2*m)^p)
    (vs : X → Fin m → Bool) (sat : ℕ) (initial : Finset X) : ℕ → List ℕ
  | 0 => []
  | j+1 => (selectAll (semanticScore h vs sat initial j) ((2*m)^p)).1 ::
      mathematicalWinners h vs sat initial j

def encodeWinners (rw : ℕ) : List ℕ → Word
  | [] => []
  | j::js => pair (mask rw j) (encodeWinners rw js)

theorem exact_history {X : Type*} {m p : ℕ} (h : 0<(2*m)^p)
    (vs : X → Fin m → Bool) (sat : ℕ) (initial : Finset X) (rw top k : ℕ)
    (sentinel : ∀ j<k,semanticScore h vs sat initial j 0<top) :
    emitAccepted rw ((2*m)^p) top (semanticScore h vs sat initial) k =
      encodeWinners rw (mathematicalWinners h vs sat initial k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [emitAccepted,mathematicalWinners,encodeWinners,same_winner _ _ _ h (sentinel k (by omega))]
    rw [ih (fun j hj=>sentinel j (by omega))]

theorem step_score {X : Type*} {m p : ℕ} (h : 0<(2*m)^p)
    (vs : X → Fin m → Bool) (sat : ℕ) (initial : Finset X) (j : ℕ) :
    (selectAll (semanticScore h vs sat initial j) ((2*m)^p)).2 =
      sat+(rankedResidual h vs sat initial (j+1)).card := by
  let q := semanticScore h vs sat initial j
  let F := rankedResidual h vs sat initial j
  let t := trialAt m p h (selectAll q ((2*m)^p)).1
  have eq : (selectAll q ((2*m)^p)).2 = q (selectAll q ((2*m)^p)).1 := by
    have a := same_winner q (q 0+1) ((2*m)^p) h (by omega)
    rw [←a]
    exact best_satisfies _ _ _ h (by omega)
  change (selectAll q ((2*m)^p)).2 = sat+(rankedResidual h vs sat initial (j+1)).card
  rw [eq]
  change sat+residualScore F vs t = sat+(F.filter (fun x=>rowPass (vs x) t)).card
  unfold residualScore
  rw [←Finset.sum_filter]
  simp

theorem terminal_correct {X : Type*} (n m B : ℕ) (hn : 0<n) (hm : 0<m) (hB : 0<B)
    (initial : Finset X) (vs : X → Fin m → Bool) (sat rw top : ℕ)
    (h : 0<(2*m)^(distanceDenom m B)) (hb : initial.card≤2^n)
    (code : ∀ x∈initial,IsCodeword (positiveRows m B hm hB) (vs x) ∧ vs x ≠ zeroWord)
    (sentinel : ∀ j<3*n,semanticScore h vs sat initial j 0<top) :
    emitAccepted rw ((2*m)^(distanceDenom m B)) top (semanticScore h vs sat initial) (3*n) =
      encodeWinners rw (mathematicalWinners h vs sat initial (3*n)) ∧
    (bestAfter (semanticScore h vs sat initial (3*n-1)) top ((2*m)^(distanceDenom m B))).2 = sat := by
  refine ⟨exact_history h vs sat initial rw top (3*n) sentinel,?_⟩
  rw [same_winner _ _ _ h (sentinel _ (by omega)),step_score,
    show 3*n-1+1=3*n by omega,ranked_code_eliminates n m B hn hm hB initial vs sat h hb code]
  simp

#print axioms same_winner
#print axioms exact_history
#print axioms terminal_correct
end ETHSharpOuter.PhysicalGreedy.Rounds
