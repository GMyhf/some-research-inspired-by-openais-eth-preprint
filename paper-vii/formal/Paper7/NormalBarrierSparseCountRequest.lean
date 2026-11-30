import Paper7.NormalBarrierSparseLearnBareSetup
import Paper7.NormalBarrierSparseCountReplay
import Paper7.NativeDfsPolynomialFiles

noncomputable section
namespace Paper7.NormalBarrier.SparseCount
open SparseRecognition (Support)
open CircuitEncoding SparseLearner SparseLearner.Loader NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
structure Job where
 p:Loader.Original
 ts:List (Support p.w)
def originalPage (q:Job):=state (start q.p)
def after (q:Job):=pair (found q.ts) (originalPage q)
theorem requested:Prints after (fun q=>Fields.bits (request q.ts)):=by
  have all_:=copy after
  have rows_:Prints after (fun q=>masks q.ts):=all_.first.second
  have k:Prints after (fun q=>tally q.ts.length):=all_.first.first
  have held:Prints after originalPage:=all_.second
  have a:=open_state (fun q:Job=>start q.p) held
  have dims_ (j:Fin 2):Prints after (fun q=>tally (vars q.p.w q.ts.length j)):=by
    fin_cases j
    · exact a.number 0
    · exact k
  exact frame after (by decide:2≤252) (fun q=>vars q.p.w q.ts.length) (fun q=>masks q.ts) dims_ rows_
theorem after_size:∃K e:ℕ,∀q:Job,(request q.ts).1≤K*((after q).length+1)^e:=by
  obtain ⟨K,e,all_⟩:=requested.computes.size_bound
  exact ⟨K,e,fun q=>by simpa only [Fields.bits,List.length_ofFn] using all_ q⟩
end Paper7.NormalBarrier.SparseCount
#print axioms Paper7.NormalBarrier.SparseCount.requested
#print axioms Paper7.NormalBarrier.SparseCount.after_size
