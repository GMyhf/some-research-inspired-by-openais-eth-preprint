import ClauseGreedySemantics
import ClauseBasisRowExact
import BinaryCodeConstruct

namespace SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.Greedy ETHSharpOuter.BinaryGreedyRank ETHSharpOuter.BinaryCode
open ETHSharpOuter.BinaryTanner
open ETHSharpOuter.PhysicalGreedy.Rounds
open Paper7 NativeDfsControl.Files

noncomputable def BankContext.initiallyBad {R : Type*} {k} (s : BankContext k)
    (Q : R → BooleanRow s) : Finset (Finset (Fin s.n)) := by
  classical
  exact Finset.univ.filter (fun A=>s.violated A ≠ zeroWord ∧ IsCodeword Q (s.violated A))

open Classical in
noncomputable def BankContext.satCount {k} (s : BankContext k) : Nat :=
  (Finset.univ.filter (fun A=>s.violated A = zeroWord)).card

open Classical in
theorem basis_ranked_count {R : Type*} {k q p : Nat} (s : BankContext k)
    (cap : 2*s.clauses.length≤2^(s.w+1)) (order : Fin q ≃ R)
    (Q : R → BooleanRow s) (h : 0<(2*s.clauses.length)^p) (j : Nat)
    (candidates : List Nat)
    (in_menu : ∀ r ∈ candidates ++ mathematicalWinners h s.violated s.satCount (s.initiallyBad Q) j,
      r < (2*s.clauses.length)^p) :
    let rs := candidates ++ mathematicalWinners h s.violated s.satCount (s.initiallyBad Q) j
    zeroCount (queryJoin s.n
      ((s.basisFrames cap (List.ofFn fun i=>Q (order i))).map s.rowTerms)
      (rs.map fun r=>s.rowTerms (s.radixWord p r cap))) =
      s.satCount + ((ETHSharpOuter.BinaryCode.rankedResidual h s.violated s.satCount
        (s.initiallyBad Q) j).filter fun A=>candidates.all
          (fun r => decide (rowPass (s.violated A) (trialAt s.clauses.length p h r)))).card := by
  dsimp only
  let rs := candidates ++ mathematicalWinners h s.violated s.satCount (s.initiallyBad Q) j
  let Test (A : Finset (Fin s.n)) := rs.all
    (fun r => decide (rowPass (s.violated A) (trialAt s.clauses.length p h r))) = true
  let P (A : Finset (Fin s.n)) := IsCodeword Q (s.violated A) ∧ Test A
  have same : zeroCount (queryJoin s.n
      ((s.basisFrames cap (List.ofFn fun i=>Q (order i))).map s.rowTerms)
      (rs.map fun r=>s.rowTerms (s.radixWord p r cap))) =
      (Finset.univ.filter P).card := by
    unfold zeroCount queryJoin
    congr 1
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (((s.basisFrames cap (List.ofFn fun i=>Q (order i))).map s.rowTerms) ++
      (rs.map fun r=>s.rowTerms (s.radixWord p r cap))).all
        (fun row=>decide (supportCount A row %2=0)) = true ↔
      IsCodeword Q (s.violated A) ∧ Test A
    rw [List.all_append, Bool.and_eq_true, basis_rows_exact]
    simp only [Test,List.all_map,Function.comp_apply,List.all_eq_true,decide_eq_true_eq]
    apply and_congr_right
    intro _
    exact ⟨fun z i hi => (radixWord_trial s cap h (in_menu i hi) A).mp (z i hi),
      fun z i hi => (radixWord_trial s cap h (in_menu i hi) A).mpr (z i hi)⟩
  rw [same,filter_full_count (fun A=>s.violated A=zeroWord) P]
  · change s.satCount + _ = s.satCount + _
    rw [winners_filter]
    apply congrArg (fun F : Finset (Finset (Fin s.n)) => s.satCount+F.card)
    ext A
    simp only [BankContext.initiallyBad,Finset.mem_filter,P,Test,rs,List.all_append,Bool.and_eq_true]
    tauto
  · intro A H
    simp [P,Test,H,IsCodeword,zeroWord,List.all_eq_true]
    intro r _
    exact rowPass_satisfying (trialAt s.clauses.length p h r)

open Classical in
theorem basis_terminal_correct {k q} (s : BankContext k)
    (nPos : 0<s.n) (B : Nat) (BPos : 0<B)
    (cap : 2*s.clauses.length≤2^(s.w+1))
    (order : Fin q ≃ Rows s.clauses.length B)
    (h : 0<(2*s.clauses.length)^ETHSharpOuter.BinaryCodeParams.distanceDenom s.clauses.length B)
    (in_menu : ∀ r ∈ mathematicalWinners h s.violated s.satCount
      (s.initiallyBad (positiveRows s.clauses.length B s.inhabitedBank BPos)) (3*s.n),
      r < (2*s.clauses.length)^ETHSharpOuter.BinaryCodeParams.distanceDenom s.clauses.length B) :
    let Q := positiveRows s.clauses.length B s.inhabitedBank BPos
    let rs := mathematicalWinners h s.violated s.satCount (s.initiallyBad Q) (3*s.n)
    zeroCount (queryJoin s.n
      ((s.basisFrames cap (List.ofFn fun i=>Q (order i))).map s.rowTerms)
      (rs.map fun r=>s.rowTerms (s.radixWord (ETHSharpOuter.BinaryCodeParams.distanceDenom s.clauses.length B) r cap))) = s.satCount := by
  dsimp only
  let Q := positiveRows s.clauses.length B s.inhabitedBank BPos
  have bound : (s.initiallyBad Q).card ≤ 2^s.n := by
    unfold BankContext.initiallyBad
    apply (Finset.card_filter_le _ _).trans
    simp
  have code : ∀ x∈s.initiallyBad Q,IsCodeword Q (s.violated x) ∧ s.violated x ≠ zeroWord := by
    intro x hx
    simp only [BankContext.initiallyBad,Finset.mem_filter,Finset.mem_univ,true_and] at hx
    exact hx.symm
  have eliminate := ranked_code_eliminates s.n s.clauses.length B nPos s.inhabitedBank BPos
    (s.initiallyBad Q) s.violated s.satCount h bound code
  have score := basis_ranked_count s cap order Q h (3*s.n) [] in_menu
  simpa [eliminate] using score

#print axioms basis_terminal_correct
#print axioms basis_ranked_count

end SharpETH.GeneralSender.ClauseBank


