import Paper7.NormalBarrierSparseWalshCITapeRecordTyped

/-! A record fold emits at most one bounded chunk per real row. The
actual external source length therefore also pays for every emitted
cell, including the initial and final chunks. -/
namespace Paper7.NormalBarrier.SparseWalshCI.TapeFold
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem emitted_size (f:Spec S R) (M:ℕ) (s:S) (rs:List R) (fit:sizes f M s rs):
    (process f s rs).2.length≤rs.length*M := by
  induction rs generalizing s with
  | nil=>simp [process]
  | cons r rs ih=>
    obtain ⟨_,_,head,remaining⟩:=fit
    have tail:=ih _ remaining
    simp only [process,List.length_append,List.length_cons,Nat.add_mul,one_mul];omega
theorem row_count (rs:List Word):rs.length≤(Scratch.Map.records rs).length := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    change rs.length+1≤(Scratch.Map.record r++Scratch.Map.records rs).length
    simp only [Scratch.Map.record,List.length_append,List.length_singleton];omega
theorem count (f:Spec S R) (s:S) (rs:List R):rs.length≤(file f s rs).length := by
  have h:=row_count (rs.map f.row);rw [List.length_map] at h
  simp only [file,RecordScan.file,List.length_append];omega

theorem input_time (f:Spec S R) (h:Ordinary f):∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀(M:ℕ) (s:S) (rs:List R),
    sizes f M s rs→(f.begin_ s).length≤M→(f.end_ (process f s rs).1).length≤M→
    ∃t≤((file f s rs).length+1)*(A*(M+1)^e),
      FileCall.Returns D o (Fields.word (file f s rs)) (Fields.word (result f s rs)) t t := by
  obtain ⟨D,o,A,e,run_⟩:=physical f h
  have poly:PolyBound (fun M=>(2*M+5)*(A*(M+1)^e)):=by repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨B,b,rate⟩:=poly
  refine ⟨D,o,B,b,?_⟩;intro M s rs fit first last
  obtain ⟨t,pt,done_⟩:=run_ M s rs fit first last
  let n:=(file f s rs).length
  have body:= (emitted_size _ _ _ _ fit).trans (Nat.mul_le_mul_right M (count f s rs))
  change (process f s rs).2.length≤n*M at body
  have sy:(result f s rs).length≤n*M+2*M:=by simp only [result,List.length_append];omega
  have volume (n m r:ℕ) (h:r≤n*m+2*m):n+r+4≤(n+1)*(2*m+5):=by nlinarith [Nat.zero_le (n*m)]
  have bound:=volume n M _ sy
  refine ⟨t,pt.trans (le_trans (Nat.mul_le_mul_right _ bound) ?_),done_⟩
  rw [Nat.mul_assoc];exact Nat.mul_le_mul_left (n+1) (rate M)

end Paper7.NormalBarrier.SparseWalshCI.TapeFold
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeFold.input_time

