import ClauseScoreReturns
import NativeModeSourceCountABI
import NativeSharpAdapter

set_option autoImplicit false
noncomputable section
namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask)
open SharpETH.Compact NativeIncidenceEnvelope NativeSourceCount

private theorem termCount_eq {n : Nat} (a : Finset (Fin n)) (terms : List (Finset (Fin n))) :
    supportCount a terms = monomialCount terms a := by
  unfold supportCount monomialCount
  rw [List.countP_eq_length_filter]

private theorem int_even_iff_nat_mod (v : Nat) : ((2 : Int) ∣ (v : Int)) ↔ v % 2 = 0 := by
  rw [show (2 : Int) = ((2 : Nat) : Int) from rfl,Int.natCast_dvd_natCast,Nat.dvd_iff_mod_eq_zero]

/-- Exact obligation between the real sender's score definition and the
same raw parity file consumed by the high-variable ordinary wrapper. -/
theorem dense_sourceCount_eq (q : Query) : sourceCount q = zeroCount q := by
  classical
  unfold sourceCount countEven zeroCount
  congr 1
  ext A
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h row hr
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
    rw [termCount_eq]
    exact (int_even_iff_nat_mod _).mp (h ⟨i,hi⟩)
  · intro h i
    apply (int_even_iff_nat_mod _).mpr
    rw [←termCount_eq]
    exact h _ (List.getElem_mem i.isLt)

/-- Both count channels serialize exactly the same n+1 bits, including at
0 and at a fully satisfying count of 2^n. No truncation or reordering. -/
theorem dense_reply_eq (q : Query) :
    lowBits (q.n+1) (sourceCount q) = mask (q.n+1) (zeroCount q) := by
  rw [dense_sourceCount_eq,lowBits_matches_native,mask,Paper7.NativeBinary.low_digits]

theorem actual_dense_reply_transport (D : Decider) (o : Fin D.k) (q : Query) (t W : Nat)
    (found : FileCall.Returns D o (Fields.word q.input)
      (Fields.word (lowBits (q.n+1) (sourceCount q))) t W) :
    FileCall.Returns D o (Fields.word q.input)
      (Fields.word (mask (q.n+1) (zeroCount q))) t W := by
  rw [dense_reply_eq] at found
  exact found

#print axioms dense_sourceCount_eq
#print axioms dense_reply_eq
#print axioms actual_dense_reply_transport
end SharpETH.GeneralSender.ClauseBank
