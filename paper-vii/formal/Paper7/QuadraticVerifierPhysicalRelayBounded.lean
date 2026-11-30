import Paper7.QuadraticVerifierPhysicalRelayChained
import Paper7.QuadraticVerifierPhysicalRelayCharges

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Relay
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages

/-- Describes a bit field produced by the concrete counting machine. -/
structure Output where
  address : ℕ→ℕ→ℕ
  length : ℕ→ℕ→ℕ
  bits : ℕ→ℕ→ℕ→List Bool

def Solves (F : Family 2) (o : Output):Prop:=
  ∃C e : ℕ,∀(n : ℕ) (qs : List (Poly n)),∃t,t≤2^qs.length*(C*(n+qs.length+1)^e) ∧
    Walsh.Stream.CountRun F (parameters n qs.length) (Walsh.Stream.memory qs) t (C*(n+qs.length+1)^e)
      (o.address n qs.length) (o.length n qs.length) (o.bits n qs.length (zeros qs.get).card)

structure Producer where
  q : ℕ
  k : ℕ
  M : Machine q k 2
  start : (n : ℕ)→List (Poly n)→Config q k 2
  out : Fin k
  home : ∀n qs i,(start n qs).head i=0
  generated : ∃A e : ℕ,∀(n : ℕ) (qs : List (Poly n)),∃p,p≤A*(n+qs.length+1)^e ∧
    let R:=run M (start n qs) p
    M.table.get (code (read R))=none ∧ R.head out=0 ∧
      ∀z b,R.tape out z b=Relativized.RawWriter.sourceCell (Fields.word (binary (exchange (Tape.summary (reduce n qs))))) z b

def Counted (P : Producer) (F : Family 2) (o : Output):Prop:=
  ∃K e : ℕ,∀(n : ℕ) (qs : List (Poly n)),let a:=reduce n qs;let g:=residual a
    ∃t,t≤2^degreeRank a*(K*(n+qs.length+1)^e) ∧
      Loader.Answer (Chain.machine F P.M P.out) (Chain.boot F P.out (P.start n qs)) (Chain.output F P.k) 0 t (K*(n+qs.length+1)^e)
        (o.address g.1 g.2.length) (o.length g.1 g.2.length) (o.bits g.1 g.2.length (zeroSet qs).card)

theorem wider (M : Machine q k B) (C : Config q k B) (out : Fin k) (h : Fin B) (t w W i l : ℕ) (b : List Bool)
    (le:w≤W) (run_:Loader.Answer M C out h t w i l b):Loader.Answer M C out h t W i l b:=by
  obtain ⟨span,rest⟩:=run_;refine ⟨?_,rest⟩
  intro j hj tape;have s:=span j hj tape;exact ⟨by omega,by omega⟩

theorem compute (P : Producer) (F : Family 2) (o : Output) (stream:Solves F o):Counted P F o:=by
  obtain ⟨A,e,generate⟩:=P.generated;obtain ⟨B,f,count_⟩:=stream
  obtain ⟨K,e',bound⟩:=(Charges.total A e B f).polynomial
  refine ⟨K,e',?_⟩;intro n qs
  let a:=reduce n qs;let g:=residual a;let xs:=exchange (Tape.summary a);let N:=n+qs.length
  let r:=degreeRank a;let c:=Loader.cost xs;let w:=B*(g.1+g.2.length+1)^f
  let dst:=o.address g.1 g.2.length;let l:=o.length g.1 g.2.length;let b:=o.bits g.1 g.2.length (zeroSet qs).card
  obtain ⟨dim,rank_,data,exact_⟩:=source qs a
  obtain ⟨dmax,rmax,masks,_⟩:=size_bounds qs a
  obtain ⟨p,charge,stopped,at0,file⟩:=generate n qs
  obtain ⟨u,time,space⟩:=count_ g.1 g.2
  have feed:Loader.requested xs=parameters g.1 g.2.length:=by rw [Loader.requested,dim,rank_]
  have core:Walsh.Stream.CountRun F (Loader.requested xs) (NativeBinary.memory (payload xs)) u w dst l b:=by
    rw [feed,data];unfold b;rw [←exact_];exact space
  obtain ⟨t,done_,actual⟩:=Chain.physical F P.M (P.start n qs) P.out xs p u w dst l b (P.home n qs) stopped at0 file core
  have nextN:g.1+g.2.length+1≤(N+1)+1:=by change g.1≤n at dmax;change g.2.length≤qs.length+1 at rmax;dsimp [N];omega
  have mem:w≤B*((N+1)+1)^f:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nextN f)
  have ut:u≤2^r*(2*(B*((N+1)+1)^f)):=by
    have h:=Nat.mul_le_mul masks mem
    change 2^g.2.length*w≤(2*(2^r))*(B*((N+1)+1)^f) at h
    calc
      u≤2^g.2.length*w:=time
      _≤(2*(2^r))*(B*((N+1)+1)^f):=h
      _=2^r*(2*(B*((N+1)+1)^f)):=by ac_rfl
  obtain ⟨clock,allSpace⟩:=Charges.work A e B f N p c u t w r (by positivity) charge (Charges.extent_fit qs a) ut mem done_
  exact ⟨t,clock.trans (Nat.mul_le_mul_left _ (bound N)),wider _ _ _ _ _ _ _ _ _ _ (allSpace.trans (bound N)) actual⟩

end Paper7.QuadraticVerifier.RankReduction.Physical.Relay
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Relay.compute

