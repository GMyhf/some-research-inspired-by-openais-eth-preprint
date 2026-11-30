import Paper7.RegionDemandD2Batch
import Paper7.RegionDemandD2Prime
import Paper7.CircuitBlocksD2OriginalRate
/-! Actual D2 with signed original entries on the same physical stack:
the public candidate meter, full jet replies and signed CRT are included.
Polynomial frame and workspace limits are independent of callback time. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.BatchFrames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitBlocks.Boundary.Monomial CircuitBlocks.Boundary.Monomial.SourceGraph
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Frames Suspend

structure Solver (ops:Fin n→Routine) (entry ground:Fin n) where
  loop_:Fin n
  check:Fin n
  gate:Fin n
  prime:Fin n
  raw:Fin n
  node:Fin n
  leaf:Fin n
  signed_:Fin n
  batch:BatchCode ops entry loop_ check gate prime
  roots:PrimeCode ops prime raw node leaf signed_ ground

attribute [local irreducible] NativeIntegerMonomial.contraction NativeNetwork.contraction Batch.Measured.bare
set_option maxHeartbeats 700000 in
theorem Solver.signed {ops:Fin n→Routine} {i ground:Fin n} (s:Solver ops i ground) (m:Table ops):
    ∃A e K:ℕ,∀(B:ℕ) (g:NativeDfsNetwork.BareGraph.Data) (archive:Word) (sign:Sign g) (mag:Magnitude g)
      (bits M W F depth:ℕ),(NativeNetwork.contraction (network g (entries sign mag))).natAbs≤2^B→
      let src:=Batch.Measured.bare (container B g archive);let P:=A*(src.length+bits+1)^e
      P≤M→P≤W→(∀q<NativeD2ReplySource.count B,∀prime:q.Prime,q≠2→SignedInput m.routine ground ⟨g,q,archive⟩ sign mag prime bits M W F depth)→
      ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(1+(F:ℝ))*NativeDfsActive.Rate.gain K g.E (degree g) ∧
      Run m.routine M W t (g.E+depth+8) (enter i src) (NativeCRTIntegerFile.file B (NativeNetwork.contraction (network g (entries sign mag)))):=by
  obtain ⟨V,v,native⟩:=s.batch.all_ m
  obtain ⟨J,j,K,field⟩:=s.roots.one m
  let job:=fun d=>J*(Batch.itemRoom d+d+1)^j
  let fee:=fun d=>V*(d+1)^v
  have poly:PolyBound (fun d=>job d+fee d*(1+job d)+fee d):=by
    dsimp only [job,fee,Batch.itemRoom,NativeD2ReplySource.count,NormalBarrier.Isolation.cap]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly;refine ⟨A,e,K,?_⟩;intro B g archive sign mag bits M W F depth bound;dsimp only;intro frame work inputs
  let f:=entries sign mag;let u:=container B g archive;let x:=Batch.Measured.bare u;let d:=x.length+bits
  let P:=A*(d+1)^e;let H:=job d;let L:=V*(x.length+1)^v;let Y:=NativeDfsActive.Rate.localTime H F K g.E (degree g)
  let fs:=weighted B g archive f bound;let ray:=NativeDfsActive.Rate.gain K g.E (degree g)
  have bytes:P≤M:=frame;have ws:P≤W:=work
  have fee_:H+fee d*(1+H)+fee d≤P:=pay d
  have xle:x.length≤d:=Nat.le_add_right ..
  have lc:L≤fee d:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right xle 1) _)
  have qle:NativeD2ReplySource.count x.length≤NativeD2ReplySource.count d:=
    Nat.add_le_add_right (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right xle 2) 2)) 1
  have mult:=Nat.mul_le_mul xle qle
  have room:Batch.itemRoom x.length≤Batch.itemRoom d:=by dsimp only [Batch.itemRoom];omega
  have calls (q:ℕ) (hq:q<Batch.Measured.N u) (prime:q.Prime) (odd:q≠2):
      Run m.routine M W Y (g.E+depth+5) (enter s.prime (Batch.Measured.candidate ⟨u,q⟩))
        (Batch.Measured.incoming ⟨u,q⟩ (Batch.Measured.counts fs q)):=by
    let z:Task:=⟨g,q,archive⟩
    have length_:(SourceGraph.source z).length≤Batch.itemRoom d:=by
      unfold SourceGraph.source Fields.bits;rw [List.length_ofFn]
      apply (Batch.item_fits B g.E g.V g.H q (content z) hq).trans
      simpa only [x,Batch.Measured.bare,Fields.bits,List.length_ofFn] using room
    have local_:J*((SourceGraph.source z).length+bits+1)^j≤H:=
      Nat.mul_le_mul_left J (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add length_ (Nat.le_add_left ..)) 1) j)
    obtain ⟨t,ht,play⟩:=field z sign mag prime bits M W F depth (local_.trans (by omega)) (local_.trans (by omega)) (inputs q hq prime odd)
    have approved:t≤Y:=by
      apply Nat.le_floor
      apply ht.trans
      rw [Nat.cast_add,Nat.cast_one,add_comm (F:ℝ) 1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr local_) (by positivity))
        (zero_le_one.trans (NativeDfsActive.Rate.gain_one ..))
    exact play.weaken approved le_rfl
  have run_:=native fs M W Y (g.E+depth+5) (show L≤M by omega) (show L≤W by omega) calls
  have value_:Batch.Measured.numeral fs=NativeCRTIntegerFile.file B (NativeNetwork.contraction (network g f)):=
    congrArg (NativeCRTIntegerFile.file B) (integer_value g f)
  rw [value_] at run_
  have ray1:1≤ray:=NativeDfsActive.Rate.gain_one ..
  have y:(Y:ℝ)≤(H:ℝ)*(1+(F:ℝ))*ray:=by
    simpa only [Nat.cast_add,Nat.cast_one,add_comm (F:ℝ) 1] using NativeDfsActive.Rate.local_le H F K g.E (degree g)
  have norm:1≤(1+(F:ℝ))*ray:=one_le_mul_of_one_le_of_one_le (by linarith only [Nat.cast_nonneg (α:=ℝ) F]) ray1
  have ext_:(1:ℝ)+(Y:ℝ)≤((1+H:ℕ):ℝ)*(1+F)*ray:=by
    calc (1:ℝ)+Y≤(1+(F:ℝ))*ray+(H:ℝ)*(1+F)*ray:=add_le_add norm y
         _=((1+H:ℕ):ℝ)*(1+F)*ray:=by push_cast;ring
  have paid:L*(1+H)≤P:=by have:=Nat.mul_le_mul_right (1+H) lc;omega
  refine ⟨L*(1+Y),?_,run_.weaken le_rfl le_rfl⟩
  calc ((L*(1+Y):ℕ):ℝ)=(L:ℝ)*(1+(Y:ℝ)):=by push_cast;rfl
       _≤(L:ℝ)*(((1+H:ℕ):ℝ)*(1+F)*ray):=mul_le_mul_of_nonneg_left ext_ (Nat.cast_nonneg _)
       _=((L*(1+H):ℕ):ℝ)*(1+F)*ray:=by push_cast;ring
       _≤(P:ℝ)*(1+F)*ray:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr paid) (by positivity)) (zero_le_one.trans ray1)

end Paper7.RegionHierarchy.Deployment.Demand.BatchFrames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.BatchFrames.Solver.signed
