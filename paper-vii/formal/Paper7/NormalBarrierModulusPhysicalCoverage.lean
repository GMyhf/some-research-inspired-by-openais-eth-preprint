import Paper7.NormalBarrierTracePhysicalTrialFile
import Paper7.QuadraticVerifierPhysicalMaskIncrement

/-! Trial division can scan one fixed h-bit counter across all requested
monic degrees j+1 ≤ h. At degree j+1 it reads just the j+1 low bits. All
monic polynomials of each degree are covered, including constant low words. -/
namespace Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan
open QuadraticVerifier QuotientRecovery QuotientRecovery.BinaryBasis RankReduction.Tape RankReduction.Physical.Walsh
def digits (n t:ℕ):Row n:=packed (character n t)
def flagAt (p:Row n) (s j:ℕ):Bool:=dividesWord (digits (j+1) s) p
def degreePrefix (p:Row n) (s j:ℕ):Bool:=(List.range j).any (flagAt p s)
def across (p:Row n) (h t:ℕ):Bool:=(List.range t).any (fun s=>degreePrefix p s h)
theorem degree_succ (p:Row n) (s j:ℕ):degreePrefix p s (j+1)=(degreePrefix p s j || flagAt p s j):=by
  simp only [degreePrefix,List.range_succ,List.any_append,List.any_cons,List.any_nil,Bool.or_false]
theorem across_succ (p:Row n) (h t:ℕ):across p h (t+1)=(across p h t || degreePrefix p t h):=by
  simp only [across,List.range_succ,List.any_append,List.any_cons,List.any_nil,Bool.or_false]
theorem digits_bit (n t:ℕ) (i:Fin n):bit (entry (digits n t) i)=t.testBit i.val:=by
  rw [digits,entry_packed];exact character_bit .. 
theorem cover {j h:ℕ} (room:j≤h) (v:Fin j→F):∃s<2^h,digits j s=packed v:=by
  let t:Fin (2^j):=(enumerate j).symm v
  refine ⟨t.val,t.isLt.trans_le (Nat.pow_le_pow_right (by decide) room),?_⟩
  exact congrArg packed ((enumerate j).apply_symm_apply v)
theorem none_iff (p:Row n) (positive:0<n):across p (n/2) (2^(n/2))=false ↔ Irreducible (divisor p):=by
  rw [←check_exact p positive,check,Option.isNone_iff_eq_none,no_small]
  constructor
  · intro clear j v
    obtain ⟨s,small,word_⟩:=cover (show j.val+1≤n/2 from j.isLt) v
    intro factor
    have yes:flagAt p s j.val=true:=by
      rw [flagAt,word_];exact (dividesWord_exact ..).mpr factor
    have hit:degreePrefix p s (n/2)=true:=List.any_eq_true.mpr ⟨j.val,List.mem_range.mpr j.isLt,yes⟩
    have yes_:across p (n/2) (2^(n/2))=true:=List.any_eq_true.mpr ⟨s,List.mem_range.mpr small,hit⟩
    rw [clear] at yes_;contradiction
  · intro no
    apply Bool.eq_false_iff.mpr
    intro found
    obtain ⟨s,_,hit⟩:=List.any_eq_true.mp found
    obtain ⟨j,jin,div⟩:=List.any_eq_true.mp hit
    exact no ⟨j,List.mem_range.mp jin⟩ (character (j+1) s) ((dividesWord_exact ..).mp div)

end Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.cover
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.none_iff

