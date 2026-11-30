import Paper7.CircuitBlocksD2CandidateCost
import Paper7.NativeDfsPolynomialBatch
import Paper7.NativeDfsFileForward

/-! Each odd prime causes exactly one field contraction, while the composite
and even candidates skip it. The controller cleans and reanchors the same
work area between calls. Its space uses the largest callee space only. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.Batch.Measured
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def reply (u:Source) (c:ℕ→ℕ→ℕ):=gathered (u.M+1) (u.l+u.r) c (N u)
theorem reply_size (u:Source) (c:ℕ→ℕ→ℕ):(reply u c).length≤replyRoom (bare u).length:=by
  unfold reply N bare Fields.bits;rw [List.length_ofFn,actual_records];exact reply_fits u.B u.M u.l u.r u.raw c
theorem batch (D:Decider) (o:Fin D.k):∃Z:Decider,∃out:Fin Z.k,∃A e:ℕ,
    ∀(u:Source) (c:ℕ→ℕ→ℕ) (T W:ℕ),
      (∀q<N u,q.Prime→q≠2→∃t≤T,FileCall.Returns D o (Fields.word (candidate ⟨u,q⟩)) (Fields.word (incoming ⟨u,q⟩ (c q))) t W)→
      let P:=A*((bare u).length+1)^e
      ∃t≤P*(1+T),FileCall.Returns Z out (Fields.word (bare u)) (Fields.word (reply u c)) t (P+16*W):=by
  obtain ⟨Q,k,B,b,candidate_⟩:=item D o
  obtain ⟨K,d,C,a,each⟩:=NativeDfsBatch.ordinary Q k
  obtain ⟨Z,out,J,j,setup⟩:=forward initial K d
  let U:=fun n=>2*n+limit n+1+replyRoom n+1
  let R:=fun n=>B*(rowSize n)^b
  let P0:=fun n=>C*(U n)^a
  have cost:PolyBound (fun n=>J*(n+1)^j+1+(limit n+1)*(P0 n+28*R n)+28*(limit n+1)+P0 n+16*R n):=by
    dsimp only [P0,R,U,rowSize,limit,replyRoom,NormalBarrier.Isolation.cap]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=cost;refine ⟨Z,out,A,e,?_⟩
  intro u c T W original_
  let n:=(bare u).length;let P:=A*(n+1)^e
  let g:NativeDfsBatch.Problem:=⟨bare u,N u⟩
  let cells:=fun q=>if odd q then emitted ⟨u,q⟩ (c q) else []
  have full:NativeDfsBatch.collected cells (N u)=reply u c:=rfl
  have measured:=scale_bounds u
  have room:(g.source.length+(NativeDfsBatch.collected cells g.N).length+1)≤U n:=by
    rw [full];change (batchInput u).length+(reply u c).length+1≤_
    rw [measured.2.2.2];have l:=reply_size u c;have lim:=measured.2.2.1
    change (reply u c).length≤replyRoom n at l;change N u≤limit n at lim
    change 2*n+N u+1+(reply u c).length+1≤2*n+limit n+1+replyRoom n+1;omega
  have calls (q:ℕ) (hq:q<N u):∃t≤R n+T,FileCall.Returns Q k
      (Fields.word (Files.pair (bare u) (tally q))) (Fields.word (cells q)) t (R n+W):=by
    have activation (yes:odd q=true):=original_ q hq (of_decide_eq_true yes).1 (of_decide_eq_true yes).2
    obtain ⟨t,ht,ok⟩:=candidate_ ⟨u,q⟩ (c q) T W activation
    have upper:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (row_bound u q (c q) hq) b)
    exact ⟨t,ht.trans (Nat.add_le_add_right upper T),space_mono ok (Nat.add_le_add_right upper W)⟩
  have pos:0<g.N:=Nat.zero_lt_succ _
  obtain ⟨t,ht,results⟩:=each g cells (R n+T) (R n+W) pos calls
  rw [full] at results
  obtain ⟨v,hv,answer⟩:=setup u _ t _ results
  let G:=C*(g.source.length+(NativeDfsBatch.collected cells g.N).length+1)^a
  have gfit:G≤P0 n:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left room _)
  have nq:N u≤limit n:=measured.2.2.1
  have work:t≤(limit n+1)*(P0 n+28*R n)+(28*(limit n+1))*T:=by
    apply ht.trans
    have h:=Nat.mul_le_mul (Nat.add_le_add_right nq 1) (Nat.add_le_add_right gfit (28*(R n+T)))
    exact h.trans_eq (by ring)
  have funded:J*(n+1)^j+1+(limit n+1)*(P0 n+28*R n)+28*(limit n+1)+P0 n+16*R n≤P:=pay n
  change v≤J*(n+1)^j+1+t at hv
  have fixed:J*(n+1)^j+1+(limit n+1)*(P0 n+28*R n)≤P:=by omega
  have Tprice:28*(limit n+1)≤P:=by omega
  have Tcap:=Nat.mul_le_mul_right T Tprice
  refine ⟨v,by change v≤P*(1+T);rw [Nat.mul_add,Nat.mul_one];omega,space_mono answer ?_⟩
  change max (J*(n+1)^j) (G+16*(R n+W))≤P+16*W
  rw [Nat.mul_add];omega

end Paper7.CircuitBlocks.Boundary.Monomial.Batch.Measured
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.Measured.batch
