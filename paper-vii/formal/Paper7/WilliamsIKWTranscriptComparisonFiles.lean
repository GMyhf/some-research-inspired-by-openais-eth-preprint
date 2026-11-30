import Paper7.WilliamsIKWTranscriptSlices
import Paper7.WilliamsIKWTranscriptCompare
import Paper7.WilliamsIKWProtocolResponseMachine

/-! Wire the actual transcript packet to both response C1 files. Both
descriptions run on all addressed grid entries. The comparison machine
computes its own long register width from the public parameters. -/
noncomputable section
namespace Paper7.WilliamsIKW.Transcript.Comparison
open WilliamsHierarchy NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitEncoding ReductionLanguages
open MainUniform MainUniform.Numbers MainUniform.SparseLogic SumCheck

theorem short_signed {α:Type} {s:α→Word} {S:Shape} {n Q w:α→ℕ}
    (i:(x:α)→Fin (S.rounds.at_ (n x))) (r:(x:α)→Challenges S (n x) (Q x)) (z:(x:α)→Fin (Q x))
    (pos:∀x,0<Q x) (fit:∀x,Q x≤2^w x) (q:N s Q) (idx:N s (fun x=>(i x).val)) (wide:N s w)
    (raw:Computes s (fun x=>history (i x) (r x) (z x))):
    Computes s (fun x=>Sample.bytes (w x) (previous (i x) (r x))) ∧ N s (fun x=>(z x).val):=by
  obtain ⟨pre,last_⟩:=short_parts i r z pos q idx raw
  refine ⟨(Responses.challenge_bank (fun x=>before (i x) (r x)) pos fit q idx wide pre).congr ?_,last_⟩
  intro x;exact congrArg (Sample.bytes (w x)) (before_values (i x) (r x))

theorem full_signed {α:Type} {s:α→Word} {S:Shape} {n Q w:α→ℕ}
    (i:(x:α)→Fin (S.rounds.at_ (n x))) (r:(x:α)→Challenges S (n x) (Q x))
    (pos:∀x,0<Q x) (fit:∀x,Q x≤2^w x) (q:N s Q) (idx:N s (fun x=>(i x).val)) (wide:N s w)
    (raw:Computes s (fun x=>challengeFile (r x))):
    Computes s (fun x=>Sample.bytes (w x) (previous (i x) (r x))) ∧ N s (fun x=>(r x (i x)).val):=by
  obtain ⟨pre,last_⟩:=full_parts i r pos q idx raw
  refine ⟨(Responses.challenge_bank (fun x=>before (i x) (r x)) pos fit q idx wide pre).congr ?_,last_⟩
  intro x;exact congrArg (Sample.bytes (w x)) (before_values (i x) (r x))

def fee (R Q m:ℕ):ℕ:=Precision.evalBits R (R+Q) (m+1)
theorem fee_file {α:Type} {s:α→Word} {R Q m:α→ℕ} (r:N s R) (q:N s Q) (w:N s m):
    N s (fun x=>fee (R x) (Q x) (m x)):=by
  let sq:=mul r (mul r (plus r (const s 1)))
  exact plus (plus (plus (plus w (const s 1)) sq) (mul r (plus (plus r q) (const s 1)))) (plus r (const s 1))

theorem within (c:Word) (R M k:ℕ) (pre:List ℤ) (j:Grid.Node R):
    Precision.Fits (Responses.answers c R M k pre j) M:=WordBits.bounded _

attribute [local irreducible] Responses.answers in
set_option maxHeartbeats 800000 in
theorem arith_file {α:Type} {s c T:α→Word} {R Q m k:α→ℕ} {pre:α→List ℤ} {z:(x:α)→Fin (Q x)}
    (code:Computes s c) (honest_:Computes s T) (rounds:N s R) (alphabet:N s Q) (short:N s m) (steps:N s k)
    (zval:N s (fun x=>(z x).val)) (fit:∀x,R x<2^(m x+1)) (room:∀x,Q x≤2^(m x+1))
    (prior:Computes s (fun x=>Sample.bytes (m x+1) (pre x))):
    Test s (fun x=>suspect (Responses.answers (c x) (R x) (m x+1) (k x) (pre x))
      (Responses.answers (T x) (R x) (m x+1) (k x) (pre x)) ((z x).val:ℤ)):=by
  let b:=fun x=>fee (R x) (Q x) (m x)
  have nlarge (x):m x+1≤b x:=by unfold b fee Precision.evalBits;omega
  have wide:=plus (fee_file rounds alphabet short) (const s 2)
  have format:Grid.Machine.Format s (fun x=>b x+2) R:=
    ⟨wide,rounds,fun _=>by omega,fun x=>(fit x).trans_le (Nat.pow_le_pow_right Nat.zero_lt_two ((nlarge x).trans (Nat.le_add_right _ _)))⟩
  have point_:=Words.nat_word s (fun x=>b x+2) (fun x=>(z x).val)
    (fun x=>(z x).isLt.trans_le ((room x).trans (Nat.pow_le_pow_right Nat.zero_lt_two ((nlarge x).trans (Nat.le_add_right _ _))))) wide zval
  have left:=Responses.answers_file code rounds short steps wide fit prior
  have right:=Responses.answers_file honest_ rounds short steps wide fit prior
  apply tested (h:=fun x=>R x+Q x) (m:=fun x=>m x+1) (b:=b) format
    (fun x=>Responses.answers (c x) (R x) (m x+1) (k x) (pre x))
    (fun x=>Responses.answers (T x) (R x) (m x+1) (k x) (pre x))
    (fun x=>((z x).val:ℤ)) left right point_
  · exact fun _ _=>within .. 
  · exact fun _ _=>within ..
  · exact fun x=>(Precision.ofNat_ (z x).val).more ((z x).isLt.le.trans (Nat.le_add_left _ _))
  · exact fun _=>Nat.le_add_right _ _
  · exact fun _=>le_rfl

def flagged (rs:Polynomial) (m:ℕ→ℕ→ℕ) (c:Request rs):Prop:=
  let R:=rs.at_ c.x.1
  let M:=m c.x.1 c.Q+1
  let k:=R-(c.round.val+1)
  let pre:=previous c.round c.challenges
  suspect (Responses.answers (right c.m) R M k pre) (Responses.answers c.T R M k pre) (c.z.val:ℤ)

theorem packet (m:ℕ→ℕ→ℕ)
    (short:N (Request.source (rs:=rs)) (fun c=>m c.x.1 c.Q))
    (fit:∀c:Request rs,rs.at_ c.x.1<2^(m c.x.1 c.Q+1)) (room:∀c:Request rs,c.Q≤2^(m c.x.1 c.Q+1)):
    Test (Request.source (rs:=rs)) (flagged rs m):=by
  let src:=Request.source (rs:=rs)
  have parts:=Request.projections (rs:=rs)
  have r:=Request.rounds_file (rs:=rs)
  have idx:=parts.2.2.2.2.1
  have q:=parts.2.2.1
  have time:=minus r (plus idx (const src 1))
  have data_:=short_signed (S:=shell rs) Request.round Request.challenges Request.z Request.positive room
    q idx (plus short (const src 1)) parts.2.2.2.2.2
  exact arith_file (parts.2.2.2.1.then_ (right_file.reindex Request.m)) parts.1 r q short time data_.2 fit room data_.1

end Paper7.WilliamsIKW.Transcript.Comparison
#print axioms Paper7.WilliamsIKW.Transcript.Comparison.short_signed
#print axioms Paper7.WilliamsIKW.Transcript.Comparison.full_signed
#print axioms Paper7.WilliamsIKW.Transcript.Comparison.arith_file
#print axioms Paper7.WilliamsIKW.Transcript.Comparison.packet
