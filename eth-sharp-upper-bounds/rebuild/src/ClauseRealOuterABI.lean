import ClauseOuterPorts
import PhysicalGreedyKernelPort
import PhysicalGreedyRound

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open NativeDfsLeaf.MaskFile (mask)
open ETHSharpOuter.PhysicalGreedy
open ETHSharpOuter.PhysicalGreedy.Rounds

theorem original_body_bytes (f : Frame) :
    f.body = retainedBody f.cnf f.basis f.accepted := rfl

theorem original_ranked_bytes (s : Live) (f : Frame) (h : s.body=f.body) :
    s.bank.request =
      rankedPort (mask s.rankWidth s.rank) (mask s.rankWidth s.bound)
        f.cnf f.basis f.accepted := by
  change pair (mask s.rankWidth s.rank) (pair (mask s.rankWidth s.bound) s.body) = _
  rw [h]
  rfl

theorem original_live_bytes (s : Live) (f : Frame) (h : s.body=f.body) :
    s.query = candidatePort (mask s.rankWidth s.rank) f.cnf f.basis f.accepted := by
  change pair (mask s.rankWidth s.rank) s.body = _
  rw [h]
  rfl

theorem actual_original_live_sender (k : Nat) (live : MeasuredHistory k → Live)
    (f : MeasuredHistory k → Frame)
    (body : ∀ s,(live s).body=(f s).body)
    (candidate : ∀ s,mask (live s).rankWidth (live s).rank=s.candidateWord)
    (cnf : ∀ s,(f s).cnf=s.rawCNF)
    (accepted : ∀ s,(f s).accepted=s.acceptedWord)
    (basisParameter : Prints (fun s=>(f s).basis) (fun s=>tally s.B)) :
    Computes (fun s=>(live s).query) (MeasuredHistory.scoreQuery (k:=k)) := by
  have read : Prints (fun s=>(live s).query)
      (fun s=>candidatePort s.candidateWord s.rawCNF (f s).basis s.acceptedWord) := by
    apply (copy (fun s=>(live s).query)).congr
    intro s
    rw [original_live_bytes _ _ (body s),candidate,cnf,accepted]
  exact read.computes.then_ (actual_retained_score_sender k (fun s=>(f s).basis) basisParameter)

#print axioms original_ranked_bytes
#print axioms original_live_bytes
#print axioms actual_original_live_sender
end SharpETH.GeneralSender.ClauseBank
