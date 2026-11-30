import Paper7.RegionDemandD1Raw
import Paper7.CircuitBlocksD2PrimeRoot
/-! On an actual odd prime, print the original D1 graph, compute its
full answer, and convert every requested signed integer to its true
monomial jet before the D1 caller continues. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.BatchFrames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitBlocks.Boundary.Monomial CircuitBlocks.Boundary.Monomial.SourceGraph
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Frames Suspend D1Frames

def PrimeSite (raw:ℕ):=Emitter SourceGraph.source (fun z=>Event.advance (enter raw (graph z).source))
theorem prime_site (raw:ℕ):Nonempty (PrimeSite raw):=emit (((enter_file raw original).tag false).tag false).computes

def SignedSite (self ground:ℕ):=CallSite Leaf.requested Leaf.oldRequest Leaf.signed (fun v=>Event.complete (Leaf.result v)) ground self

def SignedInput (R:Routine) (idx:ℕ) (z:Task) (s:Sign z.g) (b:Magnitude z.g) (prime:z.q.Prime) (height M W F depth:ℕ):Prop:=
  ∀σ i,let v:=visit z s b prime σ i;(Leaf.signed v).length≤height ∧
    Run R M W F depth (enter idx (Leaf.oldRequest v)) (Leaf.signed v)

structure PrimeCode (ops:Fin n→Routine) (entry raw node leaf signed_ ground:Fin n) where
  prepare:PrimeSite raw
  ready:ops entry=prepare.routine
  file:RawSite raw node
  fileOut:ops raw=file.routine
  d1:Core ops node leaf signed_ 1
  coef:SignedSite signed_ ground
  coefOut:ops signed_=coef.routine

attribute [local irreducible] NativeDfsActive.Direct.Problem.source NativeDfsActive.Direct.Problem.answer
  NativeNetwork.contraction NativeIntegerMonomial.contraction
set_option maxHeartbeats 800000 in
theorem PrimeCode.one {ops:Fin n→Routine} {i raw node leaf sidx ground:Fin n}
    (code:PrimeCode ops i raw node leaf sidx ground) (m:Table ops):
    ∃A e K:ℕ,∀(z:Task) (s:Sign z.g) (b:Magnitude z.g) (prime:z.q.Prime) (height M W F depth:ℕ),
      let P:=A*((SourceGraph.source z).length+height+1)^e
      P≤M→P≤W→SignedInput m.routine ground z s b prime height M W F depth→
      ∃t:ℕ,(t:ℝ)≤(P:ℝ)*(1+(F:ℝ))*NativeDfsActive.Rate.gain K z.g.E (degree z.g) ∧
      Run m.routine M W t (z.g.E+depth+5) (enter i (SourceGraph.source z)) (Batch.littleReply (value z.g (entries s b)) z.q):=by
  obtain ⟨A,a,coef⟩:=call_complete m sidx ground code.coef code.coefOut
  obtain ⟨B,b,K,core⟩:=code.d1.raw m code.file code.fileOut
  obtain ⟨H,h,head⟩:=local_bound m i code.prepare code.ready
  obtain ⟨G,g,printed⟩:=original.computes.size_bound
  let size:=fun n=>G*(n+1)^g
  let word:=fun n=>A*(81*(size n+1)+n+1)^a
  let tree:=fun n=>B*(size n+1)^b
  let front:=fun n=>H*(n+1)^h
  have poly:PolyBound (fun n=>front n+word n+tree n*(1+2*word n)+tree n):=by
    dsimp only [size,word,tree,front];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨Z,e,paid⟩:=poly;refine ⟨Z,e,K,?_⟩;intro z signs bits prime height M W F depth;dsimp only;intro frame space_ calls
  let d:=(SourceGraph.source z).length+height;let P:=Z*(d+1)^e
  let f:=entries signs bits;let v:=problem z f;let Y:=word d;let B₀:=B*(v.source.length+1)^b;let H₀:=H*((SourceGraph.source z).length+1)^h
  have pay:front d+Y+tree d*(1+2*Y)+tree d≤P:=paid d
  have bytes:P≤M:=frame;have W₀:P≤W:=space_
  have sg:(graph z).source.length≤size d:=(printed z).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_right (show (SourceGraph.source z).length≤d from Nat.le_add_right ..) 1) g))
  have vg:v.source.length≤size d:=by rw [show v.source=(graph z).source from actual_file ..];exact sg
  have flat:H₀≤front d:=Nat.mul_le_mul_left H (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right ..) 1) h)
  have bt:B₀≤tree d:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right vg 1) b)
  have legal:Entries m.routine sidx M W (2*Y+F) (depth+1) v:=by
    intro σ idx
    let q:=visit z signs bits prime σ idx
    obtain ⟨bound,child⟩:=calls σ idx
    have sz: (Leaf.requested q).length≤81*(size d+1):=(request_length z signs bits prime σ idx).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right sg 1))
    have digit:(Leaf.signed q).length≤d:=bound.trans (Nat.le_add_left ..)
    have price:A*((Leaf.requested q).length+(Leaf.signed q).length+1)^a≤Y:=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add sz digit) 1) a)
    have waiting:=coef q M W F depth (price.trans (by omega)) (price.trans (by omega)) child
    rw [show Leaf.result q=PermissionCoordinateInput.words (p z) (ell z) (coefficient (p z) z.q (entries signs bits idx q.spins)) from tensor_words ..] at waiting
    exact waiting.weaken (Nat.add_le_add_right (Nat.mul_le_mul_left 2 price) F) le_rfl
  obtain ⟨t,ht,body⟩:=core v M W (2*Y+F) (depth+1) (actual_root z f) (bt.trans (by omega)) (bt.trans (by omega)) legal
  have first:=head z M W (flat.trans (by omega)) (flat.trans (by omega))
  rw [show v.source=(graph z).source from actual_file ..,show v.answer=Batch.littleReply (value z.g f) z.q from whole_reply z f prime] at body
  let ray:=NativeDfsActive.Rate.gain K z.g.E (degree z.g)
  have ray1:1≤ray:=NativeDfsActive.Rate.gain_one ..
  have native:v.g=graph z:=actual_graph ..;rw [native] at ht
  change (t:ℝ)≤(B₀:ℝ)*(1+((2*Y+F:ℕ):ℝ))*ray at ht
  have mul:1+(2*Y+F)≤(1+2*Y)*(1+F):=by nlinarith only [Nat.zero_le (Y*F)]
  have add_:(1:ℝ)+(2*Y+F:ℕ)≤((1+2*Y:ℕ):ℝ)*(1+(F:ℝ)):=by exact_mod_cast mul
  have total:((H₀+t:ℕ):ℝ)≤((H₀+B₀*(1+2*Y):ℕ):ℝ)*(1+(F:ℝ))*ray:=by
    have hr:1≤(1+(F:ℝ))*ray:=one_le_mul_of_one_le_of_one_le (by linarith only [Nat.cast_nonneg (α:=ℝ) F]) ray1
    have front_:(H₀:ℝ)≤H₀*(1+(F:ℝ))*ray:=by rw [mul_assoc];exact le_mul_of_one_le_right (Nat.cast_nonneg _) hr
    have body_:=ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left add_ (Nat.cast_nonneg _)) (zero_le_one.trans ray1))
    calc ((H₀+t:ℕ):ℝ)=(H₀:ℝ)+t:=Nat.cast_add ..
         _≤(H₀:ℝ)*(1+F)*ray+(B₀:ℝ)*((1+2*Y:ℕ)*(1+(F:ℝ)))*ray:=add_le_add front_ body_
         _=((H₀+B₀*(1+2*Y):ℕ):ℝ)*(1+(F:ℝ))*ray:=by push_cast;ring
  have funded:H₀+B₀*(1+2*Y)≤P:=by have:=Nat.mul_le_mul_right (1+2*Y) bt;omega
  refine ⟨H₀+t,total.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr funded) (by positivity))
    (zero_le_one.trans ray1)),?_⟩
  have done_:=Suspend.advance first body
  exact done_.weaken le_rfl (by change z.g.E+(depth+1)+4≤z.g.E+depth+5;omega)

end Paper7.RegionHierarchy.Deployment.Demand.BatchFrames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.BatchFrames.PrimeCode.one
