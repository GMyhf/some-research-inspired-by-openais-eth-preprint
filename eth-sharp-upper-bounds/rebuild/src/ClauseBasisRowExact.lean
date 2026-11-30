import ClauseRowSemantics
import ClauseBasisBank
import BinaryCodeConstruct

namespace SharpETH.GeneralSender.ClauseBank
open ETHSharpOuter.Greedy ETHSharpOuter.BinaryGreedyRank ETHSharpOuter.BinaryCode
open ETHSharpOuter.BinaryTanner
open ETHSharpOuter.PhysicalGreedy.Rounds
open Paper7 NativeDfsControl.Files

theorem basisDigit_slot {k} (s : BankContext k)
    (cap : 2*s.clauses.length≤2^(s.w+1)) (row : BooleanRow s) (i : Fin s.clauses.length) :
    s.slot (s.basisDigit cap row i) = (i,row i) := by
  apply Prod.ext
  · apply Fin.ext
    change (2*i.val+(row i).toNat)/2=i.val
    cases row i with
    | false => change (2*i.val+0)/2=i.val; omega
    | true => change (2*i.val+1)/2=i.val; omega
  · change decide ((2*i.val+(row i).toNat)%2=1)=row i
    have b : (2*i.val+1)%2=1 := by omega
    cases row i <;> simp [b]

theorem basis_row_pass {k} (s : BankContext k)
    (cap : 2*s.clauses.length≤2^(s.w+1)) (row : BooleanRow s)
    (A : Finset (Fin s.n)) :
    supportCount A (s.rowTerms (s.basisFrame cap row)) % 2 = 0 ↔
      Even ((Finset.univ.filter (fun i=>row i && s.violated A i)).card) := by
  unfold BankContext.basisFrame
  rw [row_support_pass]
  have H : (fun j => s.slot (s.basisDigit cap row j)) = fun j => (j,row j) :=
    funext (basisDigit_slot s cap row)
  rw [H]
  rfl

theorem basis_rows_exact {R : Type*} {k}
    (s : BankContext k)
    (cap : 2*s.clauses.length≤2^(s.w+1)) {j : Nat}
    (order : Fin j ≃ R) (Q : R → BooleanRow s) (A : Finset (Fin s.n)) :
    ((s.basisFrames cap (List.ofFn fun i=>Q (order i))).map s.rowTerms).all
      (fun row=>decide (supportCount A row %2=0)) = true ↔ IsCodeword Q (s.violated A) := by
  simp only [BankContext.basisFrames,List.all_map,Function.comp_apply,List.all_eq_true,
    decide_eq_true_eq,IsCodeword,List.mem_ofFn]
  constructor
  · intro h r
    have p := h (Q r) ⟨order.symm r,by simp⟩
    exact (basis_row_pass s cap (Q r) A).mp p
  · intro h row hh
    obtain ⟨i,rfl⟩ := hh
    exact (basis_row_pass s cap (Q (order i)) A).mpr (h (order i))

theorem basis_keeps_satisfying {R : Type*} {k}
    (s : BankContext k) (Q : R → BooleanRow s) (A : Finset (Fin s.n))
    (sat : ∀ i,s.violated A i=false) : IsCodeword Q (s.violated A) := by
  unfold IsCodeword
  intro r
  simp [sat]

#print axioms basisDigit_slot
#print axioms basis_row_pass
#print axioms basis_rows_exact
#print axioms basis_keeps_satisfying
end SharpETH.GeneralSender.ClauseBank








