import Paper7.NormalBarrierTracePhysicalVoteFile

/-! One outer iteration. Its query uses the actual next B word and the
original circuit archive. The single complete reply is consumed by the
vote updater and the existential flag before the B counter advances. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.Voting
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open QuadraticVerifier QuotientRecovery.BinaryBasis RankReduction.Tape
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
structure Job where
  p:Problem
  j:ℕ
  live:j<2^k p
def source (a:Job):Word:=false::state a.p a.j
def frame_ (a:Job):Word:=header a.p
def position (a:Job):Word:=mask (k a.p) a.j
def regs (a:Job):=prefixes (values a.p) a.j
def register (a:Job):=stored (k a.p+1) (regs a)
def reply (a:Job):=Slice.answer (slice_ a.p a.j)
def response (a:Job):=Files.pair (reply a) (source a)
def outcome (a:Job):=decide (a.j+1=2^k a.p)::state a.p (a.j+1)

theorem input_fields:Prints source frame_ ∧ Prints source position ∧ Prints source register:=by
  let record_:=fun a:Job=>Files.pair (position a) (register a)
  have x:=dropOne (fun _:Job=>false) (fun a=>state a.p a.j)
  have r:=x.then_ (snd_ frame_ record_)
  exact ⟨x.then_ (fst_ frame_ record_),r.then_ (fst_ position register),r.then_ (snd_ position register)⟩
theorem request:Prints source (fun a=>Slice.tag_ (slice_ a.p a.j)):=by
  let c:=fun a:Job=>ExplicitFile.word a.p.C;let w:=fun a:Job=>tally a.p.w
  let m:=fun a:Job=>RawTape.bits a.p.m;let detail:=fun a:Job=>Files.pair (w a) (m a)
  have hdr:=input_fields.1;have rest:=hdr.then_ (snd_ c detail)
  have parm:Prints source (fun a=>RawTape.bits (ModulusScan.digits (k a.p) a.j)):=
    input_fields.2.1.congr (fun a=>(ModulusScan.Search.packed_bits ..).symm)
  exact (hdr.then_ (fst_ c detail)).both ((rest.then_ (fst_ w m)).both ((rest.then_ (snd_ w m)).both parm))
theorem resume_:Prints response outcome:=by
  have m:=fst_ reply source
  have src:=snd_ reply source
  have cur:=src.then_ input_fields.2.1
  let col:=fun a:Job=>k a.p+1
  have num:Reads response col regs:=read_regs (src.then_ input_fields.2.2)
  have valid (a:Job):
      let z:=2^col a
      (regs a).up<z ∧ (regs a).down<z ∧ (regs a).candidate<z ∧ values a.p a.j<z:=by
    have h:=bounds (values a.p) (2^k a.p) a.j (limited a.p)
    have pos:0<(2:ℕ)^k a.p:=by positivity
    have bigger:2^k a.p<2^col a:=by change 2^k a.p<2^(k a.p+1);rw [pow_succ];omega
    have val_:=limited a.p a.j;have live:=a.live;change (regs a).down≤(regs a).up ∧ (regs a).up+(regs a).down=a.j ∧ (regs a).candidate≤2^k a.p at h
    dsimp only;omega
  have put:=update col regs (fun a=>values a.p a.j) num m valid
  let end_:=fun a:Job=>decide (a.j+1=2^k a.p);let next_:=fun a:Job=>mask (k a.p) (a.j+1)
  have mv:=cur.then_ (advanced.reindex (fun a:Job=>(⟨k a.p,a.j,a.live⟩:Cursor)))
  exact (mv.then_ (takeBit end_ next_)).append ((src.then_ input_fields.1).both ((mv.then_ (dropOne end_ next_)).both put))
theorem k_room (p:Problem):k p≤(header p).length:=by
  simp only [k,header,NativeDfsLeaf.Product.pair_size,RawTape.bits_length];omega
theorem step:TraceClock.Runs source outcome (fun a=>2^k a.p):=by
  obtain ⟨D,o,A,e,read_⟩:=Slice.file
  have solve:TraceClock.Runs (fun a:Job=>Slice.tag_ (slice_ a.p a.j)) reply (fun a=>2^k a.p):=⟨D,o,A,e,fun a=>read_ (slice_ a.p a.j)⟩
  apply TraceClock.around (fun _=>by positivity) request solve resume_ 2 1
  intro a;have h:=k_room a.p
  simp only [reply,Slice.answer,size,Slice.width,slice_,source,List.length_cons,state,NativeDfsLeaf.Product.pair_size,pow_one]
  change a.p.d+1≤(header a.p).length at h
  omega
end Paper7.NormalBarrier.BinaryModulus.Physical.Voting
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Voting.step

