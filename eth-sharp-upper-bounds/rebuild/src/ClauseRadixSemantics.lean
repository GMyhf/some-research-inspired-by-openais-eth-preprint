import ClauseRowSemantics
import ClauseScoreReturns
import PhysicalGreedySemantic

namespace SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.Greedy ETHSharpOuter.BinaryGreedyRank

theorem slot_alphabet {k} (s : BankContext k) (d : s.Digit) :
    (alphabetRank s.clauses.length (s.slot d)).val = d.val := by
  change ((if decide (d.val%2=1) then (1 : Fin 2) else 0).val) + 2*(d.val/2) = d.val
  have := Nat.mod_lt d.val (by decide : 0<2)
  by_cases hs : d.val%2=1 <;> simp [hs] <;> omega

theorem radixWord_trial {k p r} (s : BankContext k)
    (cap : 2*s.clauses.length≤2^(s.w+1)) (h : 0<(2*s.clauses.length)^p)
    (hr : r<(2*s.clauses.length)^p) (A : Finset (Fin s.n)) :
    supportCount A (s.rowTerms (s.radixWord p r cap)) % 2 = 0 ↔
      rowPass (s.violated A) (trialAt s.clauses.length p h r) := by
  let d (i : Fin p) : s.Digit :=
    ⟨(r/(2*s.clauses.length)^i.val)%(2*s.clauses.length),
      by have q:=Nat.mod_lt (r/(2*s.clauses.length)^i.val)
           (show 0<2*s.clauses.length by have := s.inhabitedBank; omega)
         exact ⟨q.trans_le cap,by omega⟩⟩
  have words : s.radixWord p r cap = List.ofFn d := by
    apply List.ext_getElem
    · simp [BankContext.radixWord]
    · intro j hj₁ hj₂
      simp only [BankContext.radixWord, List.getElem_map, List.getElem_range,
        List.getElem_ofFn, d]
  have trial : (fun j=>s.slot (d j)) = trialAt s.clauses.length p h r := by
    funext i
    apply (alphabetRank s.clauses.length).injective
    apply Fin.ext
    rw [slot_alphabet]
    letI : NeZero ((2*s.clauses.length)^p) := ⟨h.ne'⟩
    have hh : Fin.ofNat ((2*s.clauses.length)^p) r = ⟨r,hr⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hr)
    have decode : trialAt s.clauses.length p h r i =
        (alphabetRank s.clauses.length).symm
          (finFunctionFinEquiv.symm (⟨r,hr⟩ : Fin ((2*s.clauses.length)^p)) i) := by
      unfold trialAt
      rw [hh]; rfl
    rw [decode, Equiv.apply_symm_apply]; rfl
  rw [words, row_support_pass, trial]

theorem exact_common_zero {k p} (s : BankContext k)
    (cap : 2*s.clauses.length≤2^(s.w+1)) (h : 0<(2*s.clauses.length)^p)
    (rs : List Nat) (hr : ∀ r∈rs,r<(2*s.clauses.length)^p) :
    zeroCount (s.plainQuery (rs.map fun r=>s.radixWord p r cap)) =
      (Finset.univ.filter (fun A : Finset (Fin s.n) =>
        rs.all (fun r=>decide (rowPass (s.violated A) (trialAt s.clauses.length p h r))))).card := by
  unfold zeroCount
  change (Finset.univ.filter (fun A : Finset (Fin s.n) =>
    ((rs.map (fun r=>s.radixWord p r cap)).map s.rowTerms).all
      (fun row=>decide (supportCount A row %2=0)))).card = _
  congr 1
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.all_map, Function.comp_apply,
    List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun H r hi => (radixWord_trial s cap h (hr r hi) A).mp (H r hi),
    fun H r hi => (radixWord_trial s cap h (hr r hi) A).mpr (H r hi)⟩

#print axioms slot_alphabet
#print axioms radixWord_trial
#print axioms exact_common_zero
end SharpETH.GeneralSender.ClauseBank



