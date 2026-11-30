import Paper7.RegionDemandD2Factors
/-! Actual D1/D2 direct-leaf product at positive vertex count as a
reentrant shared-stack computation. Every factor receives the same mask
and its own vertex index and contributes its full coefficient block. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.D2Frames.Factor
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open NativeDfsLeaf NativeDfsLeaf.RingFiles NativeDfsLeaf.Product Frames
open Suspend

theorem positive {ops:Fin n→Routine} (m:Table ops) (i j:Fin n)
    (phase:CallSite Product.Factor.start Product.Factor.req Product.Factor.response
      (fun v=>loopEvent i (ended v) (item v)) j i) (selected:ops i=phase.routine)
    (ctx:Word) (s w ell N:ℕ) (seed:Element s w ell) (val_:ℕ→Element s w ell) (M W F level:ℕ)
    (pos:0<N):
    let K:=Product.scale ctx s w ell N;let L:=600*(i.val+j.val+K+1);let P:=cost m.A m.e phase.A phase.e L
    L≤M→P≤W→(∀q<N,Run m.routine M W F level (enter j (pair ctx (tally q))) (block s w ell (val_ q)))→
    Run m.routine M W (N*(2*P+F)) (level+1) (enter i (false::Product.state ctx s w ell 0 N seed))
        (block s w ell (Product.total seed val_ N)):=by
  dsimp only;intro store room entries
  let K:=Product.scale ctx s w ell N;let L:=600*(i.val+j.val+K+1);let P:=cost m.A m.e phase.A phase.e L
  let acc:=Product.total seed val_
  let src:=fun q=>false::Product.state ctx s w ell q (N-q) (acc q)
  let req:=fun q=>pair ctx (tally q)
  let ans:=fun q=>block s w ell (val_ q)
  let out:=block s w ell (acc N)
  have wd:ell*PermissionModulusSchedule.degree s*w≤K:=by dsimp only [K,Product.scale];omega
  have sz (q:ℕ) (ok:q≤N):(src q).length≤8*(K+1)+1:=by
    change (Product.state ctx s w ell q (N-q) (acc q)).length+1≤_;rw [Product.state_size];dsimp only [K,Product.scale];omega
  have steps (q:ℕ) (ok:q<N):One m.routine M W P (enter i (src q)) (call j i (req q) (src q)) ∧
      One m.routine M W P (back i (src q) (ans q)) (after i N q src out):=by
    let v:Product.Factor:=⟨s,w,ell,q,N-(q+1),ctx,acc q,val_ q⟩
    have pre:v.start=src q:=by
      change false::Product.state _ _ _ _ _ (N-(q+1)+1) _=_
      rw [show N-(q+1)+1=N-q by omega]
    have res:loopEvent i (ended v) (item v)=after i N q src out:=by
      have ans_:v.updated=acc (q+1):=(Product.next seed val_ q).symm
      by_cases final_:q+1=N
      · have zero:v.remaining=0:=by change N-(q+1)=0;omega
        simp only [ended,item,zero,decide_true,if_true,loopEvent,after,final_,ans_,out];rfl
      · have more:v.remaining≠0:=by change N-(q+1)≠0;omega
        simp only [ended,item,more,decide_false,if_false,loopEvent,after,final_,Bool.false_eq_true,ans_];rfl
    have sr:(src q).length≤8*(K+1)+1:=sz _ ok.le
    have rq:(req q).length≤3*(K+1):=by
      simp only [req,Product.pair_size,tally,List.length_replicate];dsimp only [K,Product.scale];omega
    have rr:(ans q).length≤K:=by change (block ..).length≤K;rw [RingFiles.width];exact wd
    have result:(after i N q src out).code.length ≤ i.val+8*(K+1)+6:=by
      unfold after;split
      · change out.length+1≤_;change (block s w ell (acc N)).length+1≤_;rw [RingFiles.width];omega
      · have nsz:=sz (q+1) ok
        simp only [Event.code,enter,Frames.save,List.length_cons,List.length_append,ResidueSegments.unary_length];omega
    have available:extent j i v.start v.req v.response (loopEvent i (ended v) (item v))≤L:=by
      rw [pre,res]
      apply (extent_le ..).trans
      change 16*(j.val+i.val+(src q).length+(req q).length+(ans q).length+(after i N q src out).code.length+1)≤600*(i.val+j.val+K+1)
      omega
    have paid:=two_steps m i j phase selected v L M W available store room
    rw [pre,res] at paid;exact paid
  have loop:=iterated m.routine i j N M W P F level src req ans out pos steps entries
  have base:acc 0=seed:=rfl
  simpa only [src,base,Nat.sub_zero] using loop

end Paper7.RegionHierarchy.Deployment.Demand.D2Frames.Factor
#print axioms Paper7.RegionHierarchy.Deployment.Demand.D2Frames.Factor.positive
