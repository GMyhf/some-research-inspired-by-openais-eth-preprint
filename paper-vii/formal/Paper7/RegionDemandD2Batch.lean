import Paper7.RegionDemandD2PrimeFiles
/-! The full original candidate range and signed CRT are charged under
a single polynomial. Only actually selected odd primes invoke D1. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.BatchFrames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitBlocks.Boundary.Monomial CircuitBlocks.Boundary.Monomial.Batch CircuitBlocks.Boundary.Monomial.Batch.Measured
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Frames Suspend

structure BatchCode (ops:Fin n→Routine) (entry loop_ check gate prime:Fin n) where
  whole:BatchSite entry loop_
  wholeOut:ops entry=whole.routine
  step:Loop loop_ check
  stepOut:ops loop_=step.routine
  decide_:Emitter request (branch gate)
  decideOut:ops check=decide_.routine
  query:Candidate gate prime
  queryOut:ops gate=query.routine

attribute [local irreducible] Batch.Measured.bare Batch.Measured.incoming
set_option maxHeartbeats 900000 in
theorem BatchCode.all_ {ops:Fin n→Routine} {i l j k p:Fin n} (code:BatchCode ops i l j k p) (m:Table ops):
    ∃A e:ℕ,∀(f:Weighted) (M W F depth:ℕ),let P:=A*((bare f.u).length+1)^e
    P≤M→P≤W→
    (∀q<N f.u,q.Prime→q≠2→Run m.routine M W F depth (enter p (candidate ⟨f.u,q⟩)) (incoming ⟨f.u,q⟩ (counts f q)))→
    Run m.routine M W (P*(1+F)) (depth+3) (enter i (bare f.u)) (numeral f):=by
  obtain ⟨B,b,test_⟩:=local_bound m j code.decide_ code.decideOut
  obtain ⟨A,a,visit⟩:=call_complete m k p code.query code.queryOut
  obtain ⟨G,g,loop_⟩:=collect m l j code.step code.stepOut
  obtain ⟨J,h,main⟩:=call_complete m i l code.whole code.wholeOut
  let a0:=fun x=>B*(rowSize x+1)^b
  let a1:=fun x=>A*(rowSize x+1)^a
  let a2:=fun x=>G*(x+limit x+replyRoom x+2)^g
  let a3:=fun x=>J*(x+replyRoom x+1)^h
  let subtotal:=fun x=>2*a2 x+a0 x+2*a1 x
  have poly:PolyBound (fun x=>a0 x+a1 x+a2 x+2*a3 x+limit x*subtotal x+limit x):=by
    dsimp only [a0,a1,a2,a3,subtotal,rowSize,limit,replyRoom,NormalBarrier.Isolation.cap]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨Z,e,pay⟩:=poly;refine ⟨Z,e,?_⟩;intro f M W F depth;dsimp only;intro frame room children
  let x:=(bare f.u).length;let P:=Z*(x+1)^e;let H:=a0 x;let V:=a1 x;let L:=a2 x;let T:=a3 x
  let N₀:=N f.u;let cells:=fun q=>if odd q then emitted ⟨f.u,q⟩ (counts f q) else []
  have fee:H+V+L+2*T+limit x*subtotal x+limit x≤P:=pay x
  have bytes:P≤M:=frame;have mem:P≤W:=room
  have last:NativeDfsBatch.collected cells N₀=transcript f:=rfl
  have output:(transcript f).length≤replyRoom x:=reply_size f.u (counts f)
  have limit_:N₀≤limit x:=(scale_bounds f.u).2.2.1
  have each_ (q:ℕ) (hq:q<N₀):Run m.routine M W (H+2*V+F) (depth+1)
      (enter j (pair (bare f.u) (tally q))) (cells q):=by
    let t:Item:=⟨f.u,q⟩;let digits:=counts f q
    have size:(request t).length+(incoming t digits).length+1≤rowSize x:=row_bound f.u q digits hq
    have hc:B*((request t).length+1)^b≤H:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (by omega) b)
    have vc:A*((request t).length+(incoming t digits).length+1)^a≤V:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) a)
    have route:One m.routine M W H (enter j (request t)) (branch k t):=
      (test_ t M W (hc.trans (by omega)) (hc.trans (by omega))).weaken hc
    cases check:odd q with
    | false=>
      have target:branch k t=.complete []:=if_neg (show odd t.q≠true by change odd q≠true;rw [check];decide)
      rw [target] at route;have val_:cells q=[]:=if_neg (Bool.eq_false_iff.mp check)
      rw [val_];exact (Suspend.done route).weaken (by omega) (Nat.zero_le _)
    | true=>
      have target:branch k t=.advance (enter k (request t)):=if_pos check
      rw [target] at route
      have primes:=of_decide_eq_true check
      have next:=visit (t,digits) M W F depth (vc.trans (by omega)) (vc.trans (by omega)) (children q hq primes.1 primes.2)
      have combined:=Suspend.advance route next
      rw [show cells q=emitted t digits from if_pos check]
      exact combined.weaken (show H+(2*(A*((request t).length+(incoming t digits).length+1)^a)+F)≤H+2*V+F by omega) le_rfl
  let s:=NativeDfsBatch.scale (bare f.u) N₀ cells
  have sc:s+1≤x+limit x+replyRoom x+2:=by dsimp only [s,NativeDfsBatch.scale];rw [last];change x+N₀+_+1+1≤_;omega
  have lc:G*(s+1)^g≤L:=Nat.mul_le_mul_left G (Nat.pow_le_pow_left sc g)
  have sum:=loop_ (bare f.u) N₀ cells M W (H+2*V+F) (depth+1) (Nat.zero_lt_succ _)
    (lc.trans (by omega)) (lc.trans (by omega)) each_
  rw [last] at sum
  have tc:J*((bare f.u).length+(transcript f).length+1)^h≤T:=
    Nat.mul_le_mul_left J (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left output x) 1) h)
  have all_:=main f M W _ _ (tc.trans (by omega)) (tc.trans (by omega)) sum
  let c:=G*(s+1)^g;let start:=J*((bare f.u).length+(transcript f).length+1)^h
  have row:2*c+(H+2*V+F)≤subtotal x+F:=by change 2*c+(H+2*V+F)≤2*L+H+2*V+F;omega
  have cut:=Nat.mul_le_mul limit_ row;rw [Nat.mul_add (limit x)] at cut
  have ext:=Nat.mul_le_mul_right F (show limit x≤P by omega)
  apply all_.weaken _ le_rfl
  change 2*start+N₀*(2*c+(H+2*V+F))≤P*(1+F);rw [Nat.mul_add P,Nat.mul_one];omega

end Paper7.RegionHierarchy.Deployment.Demand.BatchFrames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.BatchFrames.BatchCode.all_
