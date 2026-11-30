import ClauseRealOuterABI
import ClauseScoreReturns
import PhysicalGreedyLiteralFinal

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask)
open ETHSharpOuter.PhysicalGreedy.Rounds

theorem original_final_query (k : Nat) (f : FinalJob k → Frame)
    (cnf : ∀ s,(f s).cnf=s.req.rawCNF)
    (accepted : ∀ s,(f s).accepted=s.req.acceptedWord)
    (basisParameter : Prints (fun s=>(f s).basis) (fun s=>tally s.req.B)) :
    Computes (fun s=>(f s).encode) (fun s=>s.exactQuery.input) := by
  have folded : Prints (fun s=>(f s).encode)
      (fun s=>retainedBody s.req.rawCNF (f s).basis s.req.acceptedWord) := by
    apply (final_request.reindex f).congr
    intro s
    change (f s).body = _
    rw [original_body_bytes,cnf,accepted]
  exact folded.computes.then_ (actual_final_exact_sender k (fun s=>(f s).basis) basisParameter)

/-- Actual terminal Frame.encode then a genuinely additional solver call
on N(A). The solver receives exclusively committed rows. -/
theorem original_final_N_call (k : Nat) (f : FinalJob k → Frame)
    (cnf : ∀ s,(f s).cnf=s.req.rawCNF)
    (accepted : ∀ s,(f s).accepted=s.req.acceptedWord)
    (basisParameter : Prints (fun s=>(f s).basis) (fun s=>tally s.req.B))
    (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e : Nat, ∀ s t W,
      FileCall.Returns D d (Fields.word s.exactQuery.input)
        (Fields.word (mask (s.exactQuery.n+1) (zeroCount s.exactQuery))) t W →
      let P := C*((f s).encode.length+1)^e
      ∃ u ≤ P+1+t, FileCall.Returns Z o (Fields.word (f s).encode)
        (Fields.word (mask (s.exactQuery.n+1) (zeroCount s.exactQuery))) u (max P W) :=
  attach_score_call (original_final_query k f cnf accepted basisParameter) D d
    (fun s=>mask (s.exactQuery.n+1) (zeroCount s.exactQuery))

#print axioms original_final_query
#print axioms original_final_N_call
end SharpETH.GeneralSender.ClauseBank
