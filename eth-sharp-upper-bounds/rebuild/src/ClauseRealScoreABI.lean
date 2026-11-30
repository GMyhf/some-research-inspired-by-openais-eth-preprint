import ClauseRealOuterABI

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask)
open ETHSharpOuter.PhysicalGreedy
open ETHSharpOuter.PhysicalGreedy.Rounds

theorem original_ranked_query (k : Nat) (live : MeasuredHistory k → Live)
    (f : MeasuredHistory k → Frame)
    (body : ∀ s,(live s).body=(f s).body)
    (candidate : ∀ s,mask (live s).rankWidth (live s).rank=s.candidateWord)
    (cnf : ∀ s,(f s).cnf=s.rawCNF)
    (accepted : ∀ s,(f s).accepted=s.acceptedWord)
    (basisParameter : Prints (fun s=>(f s).basis) (fun s=>tally s.B)) :
    Computes (fun s=>(live s).bank.request) (MeasuredHistory.scoreQuery (k:=k)) :=
  (strip_limit.reindex live).computes.then_
    (actual_original_live_sender k live f body candidate cnf accepted basisParameter)

theorem original_ranked_score_call (k : Nat) (live : MeasuredHistory k → Live)
    (f : MeasuredHistory k → Frame)
    (body : ∀ s,(live s).body=(f s).body)
    (candidate : ∀ s,mask (live s).rankWidth (live s).rank=s.candidateWord)
    (cnf : ∀ s,(f s).cnf=s.rawCNF)
    (accepted : ∀ s,(f s).accepted=s.acceptedWord)
    (basisParameter : Prints (fun s=>(f s).basis) (fun s=>tally s.B))
    (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e : Nat, ∀ s t W,
      FileCall.Returns D d (Fields.word s.scoreQuery)
        (Fields.word (live s).response) t W →
      let P := C*((live s).bank.request.length+1)^e
      ∃ u ≤ P+1+t, FileCall.Returns Z o (Fields.word (live s).bank.request)
        (Fields.word (live s).response) u (max P W) :=
  attach_score_call (original_ranked_query k live f body candidate cnf accepted basisParameter)
    D d (fun s=>(live s).response)

#print axioms original_ranked_query
#print axioms original_ranked_score_call
end SharpETH.GeneralSender.ClauseBank
