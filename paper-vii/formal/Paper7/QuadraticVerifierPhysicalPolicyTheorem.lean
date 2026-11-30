import Paper7.QuadraticVerifierPhysicalPolicyPrinter
import Paper7.QuadraticVerifierSelectedPolicy

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open SharedCircuit TruthCNF CircuitEncoding NativeBinary CircuitLanguages CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter ReductionLanguages Relay

def Counted (P : OutputMachine) (F : Family 2) (out : Output):Prop:=
  ∃K e : ℕ,∀{w g : ℕ}(p : Program (Gate (Fin w)) g)(o : Fin g),
    let s:=marked p o;let d:=residual s.reduction;let W:=K*(cost p o+1)^e
    ∃t,t≤2^s.rank*W ∧ Loader.Answer (Chain.machine F P.device.machine P.out)
      (Chain.boot F P.out (P.device.initial (Fields.word (Code.write (circuit p o)))))
      (Chain.output F P.device.k) 0 t W (out.address d.1 d.2.length) (out.length d.1 d.2.length) (out.bits d.1 d.2.length s.accepting)

theorem count_from (P : OutputMachine) (produce : Preprocessed P) (F : Family 2) (out : Output) (stream : Solves F out):
    Counted P F out:=by
  obtain ⟨A,e,generate⟩:=produce;obtain ⟨B,f,count_⟩:=stream
  obtain ⟨K,d,bound⟩:=(Charges.total A e B f).polynomial
  let arg:=((PolyBound.constant 3).mul (PolyBound.identity.add (PolyBound.constant 1))).add (PolyBound.constant 1)
  obtain ⟨C,l,price⟩:PolyBound (fun u=>K*(3*(u+1)+1)^d):=(PolyBound.constant K).mul (arg.pow d)
  refine ⟨C,l,?_⟩;intro w g p o;let s:=marked p o
  let n:=s.dimension;let qs:=s.rows;let a:=reduce n qs;let ds:=residual a;let xs:=exchange (Tape.summary a);let N:=3*(cost p o+1)
  let r:=degreeRank a;let c:=Loader.cost xs;let space_:=B*(ds.1+ds.2.length+1)^f
  let dst:=out.address ds.1 ds.2.length;let size:=out.length ds.1 ds.2.length;let b:=out.bits ds.1 ds.2.length (zeroSet qs).card
  obtain ⟨dim,rank_,data,exact_⟩:=source qs a
  obtain ⟨dmax,rmax,masks,_⟩:=size_bounds qs a
  obtain ⟨t₁,fee,stopped,at0,file⟩:=generate p o
  obtain ⟨u,time,space⟩:=count_ ds.1 ds.2
  have feed:Loader.requested xs=parameters ds.1 ds.2.length:=by rw [Loader.requested,dim,rank_]
  have core:Walsh.Stream.CountRun F (Loader.requested xs) (memory (payload xs)) u space_ dst size b:=by
    rw [feed,data];unfold b;rw [←exact_];exact space
  let start:=P.device.initial (Fields.word (Code.write (circuit p o)))
  obtain ⟨t,done_,actual⟩:=Chain.physical F P.device.machine start P.out xs t₁ u space_ dst size b (fun _=>rfl) stopped at0 file core
  have N_:s.budget+1≤N:=original_bound p o
  have cap:n+qs.length≤N:=(dimensions_budget s).trans (by omega)
  have high:ds.1+ds.2.length+1≤(N+1)+1:=by change ds.1≤n at dmax;change ds.2.length≤qs.length+1 at rmax;omega
  have mem:space_≤B*((N+1)+1)^f:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high f)
  have ut:u≤2^r*(2*(B*((N+1)+1)^f)):=by
    have h:=Nat.mul_le_mul masks mem
    change 2^ds.2.length*space_≤(2*(2^r))*(B*((N+1)+1)^f) at h
    calc
      u≤2^ds.2.length*space_:=time
      _≤(2*(2^r))*(B*((N+1)+1)^f):=h
      _=2^r*(2*(B*((N+1)+1)^f)):=by ac_rfl
  have extent:=(Charges.extent_fit qs a).trans (mono_fee Charges.relay _ _ cap)
  have fee':t₁≤A*(N+1)^e:=fee.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold N;omega) e))
  obtain ⟨clock,allSpace⟩:=Charges.work A e B f N t₁ c u t space_ r (by positivity) fee' extent ut mem done_
  have fit:= (bound N).trans (price (cost p o))
  refine ⟨t,clock.trans (Nat.mul_le_mul_left _ fit),?_⟩
  have word:b=out.bits ds.1 ds.2.length s.accepting:=congrArg _ (original_count s (SelectedPolicy.quadratic p o))
  change Loader.Answer _ _ _ 0 t (C*(cost p o+1)^l) dst size (out.bits ds.1 ds.2.length s.accepting)
  rw [←word];exact wider _ _ _ _ _ _ _ _ _ _ (allSpace.trans fit) actual

theorem original : Counted preprocessor Walsh.Exported.routine Walsh.Exported.spec:=
  count_from _ preprocessed _ _ Walsh.Exported.solves

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy.original

