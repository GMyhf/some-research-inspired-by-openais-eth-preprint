import Paper7.RegionDemandD2Product
import Paper7.RegionDemandD2Entries
/-! Both branches of the actual local product controller, including
the zero-tensor case which returns one without a vertex call. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.D2Frames.Factor
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open NativeDfsLeaf NativeDfsLeaf.RingFiles NativeDfsLeaf.Product
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Frames Suspend

theorem any {ops:Fin n→Routine} (m:Table ops) (p i j:Fin n)
    (start:Emitter Product.Job.start (prodEvent i)) (running:ops p=start.routine)
    (phase:CallSite Product.Factor.start Product.Factor.req Product.Factor.response
      (fun v=>loopEvent i (ended v) (item v)) j i) (selected:ops i=phase.routine)
    (ctx:Word) (s w ell N:ℕ) (seed:Element s w ell) (val_:ℕ→Element s w ell) (M W F level:ℕ):
    let K:=Product.scale ctx s w ell N;let L:=2000*(n+K+1)
    let P:=cost m.A m.e start.A start.e L;let S:=cost m.A m.e phase.A phase.e L
    L≤M→P+S≤W→(∀q<N,Suspend.Run m.routine M W F level (enter j (pair ctx (tally q))) (block s w ell (val_ q)))→
    Suspend.Run m.routine M W ((N+1)*(P+2*S+F)) (level+1) (enter p (Product.state ctx s w ell 0 N seed))
      (block s w ell (Product.total seed val_ N)):=by
  dsimp only;intro bytes space_ entries
  let K:=Product.scale ctx s w ell N;let L:=2000*(n+K+1);let P:=cost m.A m.e start.A start.e L;let S:=cost m.A m.e phase.A phase.e L
  let q:Product.Job:=⟨ctx,s,w,ell,N,seed⟩
  have pins:=p.isLt;have here:=i.isLt;have dst:=j.isLt
  have init_:q.start.length≤8*(K+1):=by
    change (Product.state ctx s w ell 0 N seed).length≤8*(K+1)
    rw [Product.state_size];dsimp only [K,Product.scale];omega
  have w0:ell*PermissionModulusSchedule.degree s*w≤K:=by dsimp only [K,Product.scale];omega
  have first:(enter p q.start).length≤L:=by simp only [enter,Frames.save,List.length_cons,List.length_append,ResidueSegments.unary_length];dsimp only [L];omega
  have end_:(prodEvent i q).code.length≤L:=by
    unfold prodEvent;split
    · change (block s w ell seed).length+1≤_;rw [RingFiles.width];dsimp only [L];omega
    · simp only [Event.code,enter,Frames.save,List.length_cons,List.length_append,ResidueSegments.unary_length];dsimp only [L];omega
  have paid:P+S≤W:=space_
  have one:=emitted m p start running q L M W first end_ bytes (show P≤W by omega)
  by_cases empty:N=0
  · have stop:prodEvent i q=.complete (block s w ell seed):=if_pos empty
    rw [stop] at one
    have out:Product.total seed val_ N=seed:=by rw [empty];rfl
    rw [out]
    have cap:P≤(N+1)*(P+2*S+F):=by rw [empty];simp only [Nat.zero_add,Nat.one_mul];omega
    exact (Suspend.done one).weaken cap (Nat.zero_le _)
  · have step_:prodEvent i q=.advance (enter i (false::q.start)):=if_neg empty
    rw [step_] at one
    let len:=600*(i.val+j.val+K+1)
    have fit:len≤L:=by dsimp only [len,L];omega
    have mono:cost m.A m.e phase.A phase.e len≤S:=by
      apply Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right fit 1) _)) _)
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right fit 1) _)
    have run_:=positive m i j phase selected ctx s w ell N seed val_ M W F level (Nat.pos_of_ne_zero empty)
      (fit.trans bytes) (mono.trans (by omega)) entries
    have whole:=Suspend.advance one run_
    have fee:=Nat.mul_le_mul_left N (Nat.add_le_add_right (Nat.mul_le_mul_left 2 mono) F)
    have extra:=Nat.mul_le_mul_left N (show 2*S+F≤P+2*S+F by omega)
    apply whole.weaken _ le_rfl
    change P+N*(2*cost m.A m.e phase.A phase.e len+F)≤(N+1)*(P+2*S+F);rw [Nat.add_mul,Nat.one_mul];omega

end Paper7.RegionHierarchy.Deployment.Demand.D2Frames.Factor
#print axioms Paper7.RegionHierarchy.Deployment.Demand.D2Frames.Factor.any
