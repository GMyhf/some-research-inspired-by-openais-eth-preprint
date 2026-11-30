import Paper7.RegionDemandPairBudget
import Paper7.RegionDemandFrameIteration
import Paper7.NativeDfsBatchSource
/-! Positive finite collection on the shared stack. The loop retains
the real context, current ordinal and full prefix of all returned bits. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.BatchFrames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Frames Suspend
open NativeDfsBatch

def ended (v:Step):Bool:=decide (v.remaining=0)
def item (v:Step):Word:=if v.remaining=0 then v.acc++v.answer else state v.context_ (v.index+1) v.remaining (v.acc++v.answer)
theorem update (v:Step):v.result=ended v::item v:=by by_cases hold:v.remaining=0 <;>simp [Step.result,ended,item,hold]
def Loop (self child:ℕ):=CallSite Step.start Step.request Step.answer (fun v=>loopEvent self (ended v) (item v)) child self
theorem loop_site (self child:ℕ):Nonempty (Loop self child):=by
  apply Frames.split _ _ _ _ _ _ Step.issue.computes
  exact (Step.resume_.congr update).computes.then_ (loop_file self ended item).computes

theorem collect {ops:Fin n→Routine} (m:Table ops) (i j:Fin n) (s:Loop i j) (sel:ops i=s.routine):
    ∃A e:ℕ,∀(ctx:Word) (N:ℕ) (at_:ℕ→Word) (M W F depth:ℕ),0<N→let P:=A*(scale ctx N at_+1)^e
    P≤M→P≤W→(∀q<N,Run m.routine M W F depth (enter j (pair ctx (tally q))) (at_ q))→
    Run m.routine M W (N*(2*P+F)) (depth+1) (enter i (false::state ctx 0 N [])) (collected at_ N):=by
  obtain ⟨B,b,raw⟩:=pair_budget m i j s sel
  have poly:PolyBound (fun d=>B*(8*(d+1))^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly;refine ⟨A,e,?_⟩;intro ctx N at_ M W F depth pos;dsimp only;intro bytes room children
  let K:=scale ctx N at_;let P:=A*(K+1)^e
  let out:=collected at_ N;let src:=fun q=>false::state ctx q (N-q) (collected at_ q)
  let req:=fun q=>pair ctx (tally q)
  have steps (q:ℕ) (idx:q<N):One m.routine M W P (enter i (src q)) (call j i (req q) (src q)) ∧
      One m.routine M W P (back i (src q) (at_ q)) (after i N q src out):=by
    let a:Step:=⟨ctx,q,N-(q+1),collected at_ q,at_ q⟩
    have rem:(N-(q+1))+1=N-q:=by omega
    have initial:a.start=src q:=by unfold Step.start;change false::state ctx q (N-(q+1)+1) (collected at_ q)=_;rw [rem]
    have final:loopEvent i (ended a) (item a)=after i N q src out:=by
      by_cases eq:q+1=N
      · have stop:a.remaining=0:=by change N-(q+1)=0;omega
        simp only [ended,item,stop,decide_true,if_true,loopEvent,after,eq]
        change Event.complete (collected at_ q++at_ q)=Event.complete (collected at_ N);rw [←next,eq]
      · have go:a.remaining≠0:=by change N-(q+1)≠0;omega
        simp only [ended,item,go,decide_false,if_false,loopEvent,after,eq,Bool.false_eq_true]
        change Event.advance (enter i (false::state ctx (q+1) (N-(q+1)) (collected at_ q++at_ q)))=_
        rw [←next]
    have old:=prefix_size at_ q N idx.le;have entry:=entry_size at_ q N idx
    have size:a.start.length+a.answer.length+1≤8*(K+1):=by
      rw [initial];simp only [src,List.length_cons,state_size];change _+(at_ q).length+1≤8*(K+1);dsimp only [K,scale];omega
    have fee:B*(a.start.length+a.answer.length+1)^b≤P:=(Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _)).trans (pay K)
    obtain ⟨before,after_⟩:=raw a M W (fee.trans bytes) (fee.trans room)
    have first:=before.weaken fee;have last:=after_.weaken fee;rw [initial] at first last;rw [final] at last;exact ⟨first,last⟩
  have run_:=iterated m.routine i j N M W P F depth src req at_ out pos steps children
  simpa only [src,Nat.sub_zero,collected,List.range_zero,List.flatMap_nil] using run_

end Paper7.RegionHierarchy.Deployment.Demand.BatchFrames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.BatchFrames.collect
