import PhysicalGreedyRanked
import BinaryCodeConstruct

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask)
open Paper7.NativeDfsControl.Exchange.Controller
open ETHSharpOuter.PhysicalGreedy
open ETHSharpOuter.BinaryLocal ETHSharpOuter.BinaryCode ETHSharpOuter.BinaryCodeParams
open ETHSharpOuter.BinaryWalsh ETHSharpOuter.ETHSharpWalsh.WalshExistence

def acceptScore (test : Nat→Bool) (j : Nat) : Nat :=
  if test j then 0 else 1

private theorem before_hit_positive (test : Nat→Bool) (k : Nat)
    (no : ∀ i<k,test i=false) : 0<(bestAfter (acceptScore test) 2 k).2 := by
  induction k with
  | zero => change 0<(2:Nat); decide
  | succ k ih =>
    have old := ih (fun i hi=>no i (by omega))
    have h : acceptScore test k=1 := by simp [acceptScore,no k (by omega)]
    change 0 < (if acceptScore test k < (bestAfter (acceptScore test) 2 k).2
      then (k,acceptScore test k) else bestAfter (acceptScore test) 2 k).2
    rw [h]
    by_cases g : 1 < (bestAfter (acceptScore test) 2 k).2
    · simp [g]
    · simpa only [if_neg g] using old

private theorem stable_zero (score : Nat→Nat) (top start fuel : Nat)
    (h : (bestAfter score top start).2=0) :
    bestAfter score top (start+fuel)=bestAfter score top start := by
  induction fuel with
  | zero => simp
  | succ fuel ih =>
    rw [Nat.add_succ,bestAfter,ih]
    simp only [h,Nat.not_lt_zero,if_false]

theorem first_hit_incumbent (test : Nat→Bool) (limit winner : Nat)
    (hit : rankedFind test limit 0=some winner) :
    bestAfter (acceptScore test) 2 limit = (winner,0) := by
  obtain ⟨_,lt,good,early⟩ := ranked_hit test limit 0 winner hit
  have before_ := before_hit_positive test winner
    (fun i hi=>early i (Nat.zero_le i) hi)
  have selected : bestAfter (acceptScore test) 2 (winner+1)=(winner,0) := by
    simp [bestAfter,acceptScore,good,before_]
  have stable := stable_zero (acceptScore test) 2 (winner+1) (limit-(winner+1))
    (by rw [selected])
  rw [show winner+1+(limit-(winner+1))=limit by omega,selected] at stable
  exact stable

def searchEnd (rw limit winner : Nat) (body : Word) : Bank :=
  ⟨mask rw limit,mask rw winner,mask 2 0,pair (mask rw limit) body⟩

/-- Actual fixed scan of numeric ranks with one retained incumbent.
The test program is a real file call for every rank, not a mathematical
oracle or supplied successful matrix. The rank witness is a proof index. -/
theorem actual_first_rank (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e K h : Nat,
      ∀ (rw limit : Nat) (body : Word) (test : Nat→Bool) (T W : Nat→Nat) (winner : Nat),
      0<limit → limit<2^rw → rankedFind test limit 0=some winner →
      (∀ j<limit,FileCall.Returns D d
        (Fields.word (render rw 2 limit body (acceptScore test) 2 j).request)
        (Fields.word (mask 2 (acceptScore test j))) (T j) (W j)) →
      let states := fun j => (render rw 2 limit body (acceptScore test) 2 j).encode
      let p := fun j => C*((false::states j).length+2+1)^e
      let fixed := K*((states 0).length+(states limit).length+1)^h
      ∃ u ≤ fixed + spent states (fun j=>p j+T j) limit,
        FileCall.Returns Z o (Fields.word (states 0)) (Fields.word (searchEnd rw limit winner body).encode) u
          (max fixed (spaceAt states (fun j=>p j+W j) limit)) := by
  obtain ⟨Z,o,C,e,K,h,scan⟩ := actual_ranked_loop D d
  refine ⟨Z,o,C,e,K,h,?_⟩
  intro rw limit body test T W winner pos cap found call_
  have accepts_lt (j : Nat) : acceptScore test j<2^2 := by
    cases h : test j <;> simp [acceptScore,h]
  obtain ⟨u,hu,run⟩ := scan rw 2 limit 2 body (acceptScore test) T W pos cap
    (by decide) (fun j _=>accepts_lt j) call_
  refine ⟨u,hu,?_⟩
  have endEq : (render rw 2 limit body (acceptScore test) 2 limit).encode =
      (searchEnd rw limit winner body).encode := by
    unfold render searchEnd
    rw [first_hit_incumbent test limit winner found]
  exact endEq ▸ run

theorem actual_graph_domain (m B : Nat) (hm : 0<m) (hB : 0<B) :
    ∃ winner, rankedFind
      (fun rank=>decide (Good (gapDenom m B) (shiftAt (dimension m B) (degree m B) rank)))
      (2^(degree m B*dimension m B)) 0 = some winner :=
  ⟨graphRank m B,graphRank_isSome m B hm hB⟩

theorem actual_local_domain (m B : Nat) (hm : 0<m) (hB : 0<B) :
    ∃ winner, rankedFind (rankedGood (localRows m B) (degree m B)
      (localCut (degree m B) B (logSize m))) (2^(localRows m B*degree m B)) 0 = some winner :=
  ⟨localRank m B, localRank_isSome m B hm hB⟩

#print axioms first_hit_incumbent
#print axioms actual_first_rank
#print axioms actual_graph_domain
#print axioms actual_local_domain
end SharpETH.GeneralSender.ClauseBank

