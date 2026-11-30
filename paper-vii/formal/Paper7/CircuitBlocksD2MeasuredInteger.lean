import Paper7.CircuitBlocksD2CandidateBatch
import Paper7.CircuitBlocksD2RecordedInteger
import Paper7.CircuitBlocksD2OriginalInteger
import Paper7.NativeDfsFileSplit

/-! This ordinary computation starts on the single original integer-network
file, queries exactly the odd prime rows, and produces a signed MSB integer.
All-time space retains the largest external work area with constant factor. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.Batch.Measured
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
structure Weighted where
  u:Source
  w:Fin (u.l+u.r)→(Fin u.M→Bool)→ℤ
  bound:(NativeIntegerMonomial.contraction w).natAbs≤2^u.B
def counts (f:Weighted):=NativeD2ReplyInteger.histogram f.w
def transcript (f:Weighted):=reply f.u (counts f)
def frozen (f:Weighted):=Files.pair (transcript f) (bare f.u)
def numeral (f:Weighted):=NativeCRTIntegerFile.file f.u.B (NativeIntegerMonomial.contraction f.w)

theorem postprocess:Prints frozen numeral:=by
  let values:=fun f:Weighted=>NativeD2ReplySource.parameters f.u.B (f.u.M+1) (f.u.l+f.u.r)
  have src:Prints frozen (bare∘Weighted.u):=(copy frozen).second
  have arg (i:Fin 5):Prints frozen (fun f=>tally (params_ f.u i)):=src.then_ ((field_ i).reindex Weighted.u)
  have ns (i:Fin 3):Prints frozen (fun f=>tally (values f i)):=by
    fin_cases i
    · exact arg 0
    · exact (arg 1).successor
    · exact (arg 2).tallyAdd (arg 3)
  have make:=Files.frame frozen (by decide:3≤252) values transcript ns (copy frozen).first
  obtain ⟨D,o,F,A,e,clk,done_⟩:=recorded_integer
  apply make.raw clk;intro f
  have rs:transcript f=Scratch.Map.media (body (f.u.M+1) (f.u.l+f.u.r) (counts f)) (primes f.u.B):=actual_records ..
  change Fields.bits (F (WordSimulation.MultiTape.CounterCode.Stmt.Emitter.RawFamily.binarySource _ (values f) (transcript f)))=_
  rw [rs];exact done_ f.u.B f.u.M (f.u.l+f.u.r) f.w f.bound

theorem complete (D:Decider) (o:Fin D.k):
    ∃Z:Decider,∃out:Fin Z.k,∃A e:ℕ,∀(f:Weighted) (T W:ℕ),
      (∀q<N f.u,q.Prime→q≠2→∃t≤T,FileCall.Returns D o (Fields.word (candidate ⟨f.u,q⟩))
        (Fields.word (littleReply f.w q)) t W)→
      let P:=A*((bare f.u).length+1)^e
      ∃t≤P*(1+T),FileCall.Returns Z out (Fields.word (bare f.u)) (Fields.word (numeral f)) t (P+16*W):=by
  obtain ⟨L,l,B,b,enumerate⟩:=batch D o
  obtain ⟨Z,out,C,c,finish⟩:=callback (copy (bare∘Weighted.u)) postprocess L l
  have fee:PolyBound (fun n=>C*(n+replyRoom n+1)^c+B*(n+1)^b):=by
    unfold replyRoom NormalBarrier.Isolation.cap
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,bill⟩:=fee;refine ⟨Z,out,A,e,?_⟩;intro f T W local_
  let n:=(bare f.u).length;let P:=A*(n+1)^e;let S:=B*(n+1)^b
  let H:=C*(n+(transcript f).length+1)^c
  have lim:(transcript f).length≤replyRoom n:=reply_size f.u (counts f)
  have bound:H+S≤P:=(Nat.add_le_add_right (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) _)) S).trans (bill n)
  obtain ⟨t,ht,run_⟩:=enumerate f.u (counts f) T W local_
  obtain ⟨w,hw,ok⟩:=finish f t (S+16*W) run_
  have smul:=Nat.mul_le_mul_right T (show S≤P by omega)
  change t≤S*(1+T) at ht;change w≤H+t at hw;rw [Nat.mul_add,Nat.mul_one] at ht
  refine ⟨w,by change w≤P*(1+T);rw [Nat.mul_add,Nat.mul_one];omega,space_mono ok ?_⟩
  change H+(S+16*W)≤P+16*W;omega
end Paper7.CircuitBlocks.Boundary.Monomial.Batch.Measured
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.Measured.postprocess
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.Measured.complete
