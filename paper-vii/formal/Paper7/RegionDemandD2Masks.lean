import Paper7.RegionDemandD2Product
import Paper7.NativeDfsLeafAllMasks
/-! Complete direct-leaf mask enumeration, with no exponential counter
supplied to the evaluator. The actual carried mask produces either the
next frame or the fully accumulated polynomial-ring block. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.D2Frames.Mask
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open NativeDfsLeaf NativeDfsLeaf.RingFiles NativeDfsLeaf.MaskSum Frames Suspend
open scoped BigOperators

theorem all_ {ops:Fin n→Routine} (m:Table ops) (i j:Fin n)
    (phase:CallSite Sample.start Sample.request Sample.response (fun v=>loopEvent i (ended v) (item v)) j i)
    (selected:ops i=phase.routine) (ctx:Word) (s w ell N E:ℕ) (val_:ℕ→Element s w ell) (M W F level:ℕ):
    let K:=MaskSum.scale ctx s w ell N E;let L:=900*(i.val+j.val+K+1);let P:=cost m.A m.e phase.A phase.e L
    L≤M→P≤W→(∀h<2^E,Run m.routine M W F level
      (enter j (Product.state (pair ctx (MaskFile.mask E h)) s w ell 0 N 1)) (block s w ell (val_ h)))→
    Run m.routine M W (2^E*(2*P+F)) (level+1) (enter i (false::MaskSum.state ctx s w ell N (MaskFile.mask E 0) 0))
      (block s w ell (∑h∈Finset.range (2^E),val_ h)):=by
  dsimp only;intro store room children
  let K:=MaskSum.scale ctx s w ell N E;let L:=900*(i.val+j.val+K+1);let P:=cost m.A m.e phase.A phase.e L
  let num:=2^E;let acc:=fun j=>∑h∈Finset.range j,val_ h
  let src:=fun j=>false::MaskSum.state ctx s w ell N (MaskFile.mask E j) (acc j)
  let req:=fun j=>Product.state (pair ctx (MaskFile.mask E j)) s w ell 0 N 1
  let ans:=fun j=>block s w ell (val_ j);let out:=block s w ell (acc num)
  have wd:ell*PermissionModulusSchedule.degree s*w≤K:=by dsimp only [K,MaskSum.scale,Product.scale];omega
  have sz (q:ℕ):(src q).length≤10*(K+1)+1:=Nat.add_le_add_right (MaskSum.bound_state ctx s w ell N E q _) 1
  have steps (q:ℕ) (ok:q<num):One m.routine M W P (enter i (src q)) (call j i (req q) (src q)) ∧
      One m.routine M W P (back i (src q) (ans q)) (after i num q src out):=by
    let v:Sample:=⟨s,w,ell,N,⟨E,q,ok⟩,ctx,acc q,val_ q⟩
    have next:acc (q+1)=acc q+val_ q:=Finset.sum_range_succ ..
    have res:loopEvent i (ended v) (item v)=after i num q src out:=by
      by_cases stop:q+1=num
      · have end_:v.cursor.n+1=2^v.cursor.E:=stop
        simp only [ended,item,end_,decide_true,if_true,loopEvent,after,stop]
        change Event.complete (block s w ell (acc q+val_ q))=Event.complete (block s w ell (acc num))
        rw [←next,stop]
      · have more:v.cursor.n+1≠2^v.cursor.E:=stop
        simp only [ended,item,more,decide_false,if_false,loopEvent,after,stop,Bool.false_eq_true]
        change Event.advance (enter i (false::MaskSum.state ctx s w ell N (MaskFile.mask E (q+1)) (acc q+val_ q)))=_
        rw [←next]
    have sr:=sz q
    have rq:(req q).length≤24*(K+1):=by
      change (Product.state _ _ _ _ _ _ _).length≤_
      rw [Product.state_size,Product.pair_size,MaskFile.size]
      dsimp only [K,MaskSum.scale,Product.scale];omega
    have rr:(ans q).length≤K:=by change (block ..).length≤K;rw [RingFiles.width];exact wd
    have result:(after i num q src out).code.length ≤ i.val+10*(K+1)+6:=by
      unfold after;split
      · change (block s w ell (acc num)).length+1≤_;rw [RingFiles.width];omega
      · have nsz:=sz (q+1)
        simp only [Event.code,enter,Frames.save,List.length_cons,List.length_append,ResidueSegments.unary_length];omega
    have fit:extent j i v.start v.request v.response (loopEvent i (ended v) (item v))≤L:=by
      rw [res];apply (extent_le ..).trans
      change 16*(j.val+i.val+(src q).length+(req q).length+(ans q).length+(after i num q src out).code.length+1)≤900*(i.val+j.val+K+1)
      omega
    have paid:=two_steps m i j phase selected v L M W fit store room
    rw [res] at paid;exact paid
  have run_:=iterated m.routine i j num M W P F level src req ans out (Nat.two_pow_pos E) steps children
  have zero:acc 0=0:=by simp [acc]
  simpa only [src,zero] using run_

end Paper7.RegionHierarchy.Deployment.Demand.D2Frames.Mask
#print axioms Paper7.RegionHierarchy.Deployment.Demand.D2Frames.Mask.all_
