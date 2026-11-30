import Paper7.CircuitBlocksD2MeasuredInteger
import Paper7.CircuitBlocksD2PrimeRoot

/-! End-to-end reference on the original compact graph and signed entry
procedure. The exact direct backend can be replaced at its single whole-vector
D1 interface. The displayed direct clock retains its true 2^M factor. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsNetwork.BareGraph
def container (B:ℕ) (g:Data) (archive:Word):Batch.Measured.Source:=
  ⟨B,g.E,g.V,g.H,Files.pair g.raw archive⟩
def weighted (B:ℕ) (g:Data) (archive:Word) (f:Entry g)
    (h:(NativeNetwork.contraction (network g f)).natAbs≤2^B):Batch.Measured.Weighted:=
  ⟨container B g archive,value g f,(integer_value g f) ▸ h⟩

/-- A common scale R bounds the real per-prime executions. The time factor is
charged to every actual candidate, while the ordinary batch controller resets
its workspace between requests. -/
theorem all_primes (F:Decider) (f:Fin F.k) (K k cT cW:ℕ):
    ∃Z:Decider,∃out:Fin Z.k,∃A e:ℕ,∀(B:ℕ) (g:Data) (archive:Word) (v:Entry g) (height T W R:ℕ),
      0<R→(NativeNetwork.contraction (network g v)).natAbs≤2^B→
      (∀q<NativeD2ReplySource.count B,∀_prime:q.Prime,q≠2→
        let z:Task:=⟨g,q,archive⟩
        let S:=K*((source z).length+height+1)^k
        ∃t≤R*(S+cT*(g.V+g.H+1)*T),FileCall.Returns F f (Fields.word (source z))
          (Fields.word (Batch.littleReply (value g v) q)) t (S+cW*W))→
      let x:=Batch.Measured.bare (container B g archive);let P:=A*(x.length+height+1)^e
      ∃t≤R*P*(1+T),FileCall.Returns Z out (Fields.word x)
        (Fields.word (NativeCRTIntegerFile.file B (NativeNetwork.contraction (network g v)))) t (P+16*cW*W):=by
  obtain ⟨Z,out,C,c,all_⟩:=Batch.Measured.complete F f
  let entry_:=fun n=>K*(Batch.itemRoom n+n+1)^k;let caller:=fun n=>C*(n+1)^c
  let unit:=fun n=>entry_ n+cT*(n+1)
  have fee:PolyBound (fun n=>caller n*(1+unit n)+caller n+16*entry_ n):=by
    dsimp only [caller,entry_,unit,Batch.itemRoom,NativeD2ReplySource.count,NormalBarrier.Isolation.cap]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,price⟩:=fee;refine ⟨Z,out,A,e,?_⟩
  intro B g archive v height T W R Rpos bound physical
  let u:=container B g archive;let input:=Batch.Measured.bare u;let n:=input.length+height;let P:=A*(n+1)^e
  let fs:=weighted B g archive v bound
  let O:=R;let priceT:=O*unit n*(1+T)
  have in0:input.length≤n:=Nat.le_add_right ..
  have room:Batch.itemRoom input.length≤Batch.itemRoom n:=by
    have qle:NativeD2ReplySource.count input.length≤NativeD2ReplySource.count n:=
      Nat.add_le_add_right (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (Nat.add_le_add_right in0 2) 2)) 1
    have mul:=Nat.mul_le_mul in0 qle
    dsimp only [Batch.itemRoom];omega
  have vertices:g.V+g.H≤n:=(Batch.Measured.scale_bounds u).2.1.trans in0
  have calls (q:ℕ) (hq:q<Batch.Measured.N u) (prime:q.Prime) (odd:q≠2):∃t≤priceT,
      FileCall.Returns F f (Fields.word (Batch.Measured.candidate ⟨u,q⟩)) (Fields.word (Batch.littleReply fs.w q)) t (entry_ n+cW*W):=by
    let z:Task:=⟨g,q,archive⟩
    obtain ⟨t,ht,ok⟩:=physical q hq prime odd
    have fit:(source z).length≤Batch.itemRoom n:=by
      unfold source Fields.bits;rw [List.length_ofFn]
      have raw:=Batch.item_fits B g.E g.V g.H q (content z) hq
      apply raw.trans
      simpa only [input,Batch.Measured.bare,Fields.bits,List.length_ofFn] using room
    have hheight:height≤n:=Nat.le_add_left ..
    have extra:K*((source z).length+height+1)^k≤entry_ n:=Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by omega) k)
    have mul_:=Nat.mul_le_mul_right T (Nat.mul_le_mul_left cT (Nat.add_le_add_right vertices 1))
    have pay_:K*((source z).length+height+1)^k+cT*(g.V+g.H+1)*T≤unit n*(1+T):=by
      have split_:unit n*(1+T)=entry_ n+cT*(n+1)+(entry_ n*T+(cT*(n+1))*T):=by dsimp only [unit];ring
      rw [split_];omega
    exact ⟨t,ht.trans ((Nat.mul_le_mul_left O pay_).trans_eq (Nat.mul_assoc ..).symm),space_mono ok (Nat.add_le_add_right extra _)⟩
  obtain ⟨t,ht,ok⟩:=all_ fs priceT (entry_ n+cW*W) calls
  let H:=C*(input.length+1)^c
  have callCap:H≤caller n:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right in0 1) _)
  have pay_:caller n*(1+unit n)+caller n+16*entry_ n≤P:=price n
  have Hp:caller n*(1+unit n)≤P:=by omega
  have one:1≤O*(1+T):=Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.ne_of_gt Rpos) (by omega))
  have improve:1+priceT≤O*(1+unit n)*(1+T):=by
    have dec:O*(1+unit n)*(1+T)=O*(1+T)+priceT:=by dsimp only [priceT];ring
    rw [dec];omega
  have cost:=Nat.mul_le_mul callCap improve
  have comp:caller n*(O*(1+unit n)*(1+T))=O*(caller n*(1+unit n))*(1+T):=by ring
  rw [comp] at cost
  have ans:Batch.Measured.numeral fs=NativeCRTIntegerFile.file B (NativeNetwork.contraction (network g v)):=
    congrArg (NativeCRTIntegerFile.file B) (integer_value g v)
  rw [ans] at ok
  refine ⟨t,ht.trans (cost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left O Hp))),space_mono ok ?_⟩
  have extra:H+16*entry_ n≤P:=by omega
  calc H+16*(entry_ n+cW*W)=(H+16*entry_ n)+(16*cW)*W:=by ring
       _≤P+(16*cW)*W:=Nat.add_le_add_right extra _


theorem direct_file (D:Decider) (o:Fin D.k):
    ∃Z:Decider,∃out:Fin Z.k,∃A e:ℕ,∀(B:ℕ) (g:Data) (archive:Word) (s:Sign g) (b:Magnitude g) (height T W:ℕ),
      (NativeNetwork.contraction (network g (entries s b))).natAbs≤2^B→
      (∀q<NativeD2ReplySource.count B,∀prime:q.Prime,q≠2→OriginalEntries ⟨g,q,archive⟩ s b prime D o height T W)→
      let x:=Batch.Measured.bare (container B g archive);let P:=A*(x.length+height+1)^e
      ∃t≤(2^g.E+1)*P*(1+T),FileCall.Returns Z out (Fields.word x)
        (Fields.word (NativeCRTIntegerFile.file B (NativeNetwork.contraction (network g (entries s b))))) t (P+4096*W):=by
  obtain ⟨F,f,K,k,contract⟩:=direct D o
  obtain ⟨Z,out,A,e,run_⟩:=all_primes F f K k 784 256
  exact ⟨Z,out,A,e,fun B g archive s b height T W bound physical=>
    run_ B g archive (entries s b) height T W (2^g.E+1) (Nat.zero_lt_succ _) bound
      (fun q hq prime odd=>contract ⟨g,q,archive⟩ s b prime height T W (physical q hq prime odd))⟩

end Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.all_primes
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.direct_file
