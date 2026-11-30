import Paper7.NormalBarrierTracePhysicalSparseShape
import Paper7.NativeDfsUnaryRecordList
/-! The compact field scan is evaluated on the original Boolean predicate,
including the zero-dimensional cube and the empty spectrum. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.Spectral
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages CircuitEncoding
open QuadraticVerifier QuotientRecovery.BinaryBasis RankReduction.Tape TraceSlices
attribute [local instance] Voting.FieldOrder.finite

theorem constant_result (K:Type) [Field K] [Fintype K] [Algebra F K] (order:Fin (Fintype.card K)≃K)
    (f:X w→Bool) (c:Bool) (same:∀x,f x=c):TraceSlices.result K order f=TraceSlices.accepted f:=by
  classical
  let n:=if c then Fintype.card K else 0
  have chosen:TraceSlices.voted K order f=n:=by
    apply TraceSlices.majority_rule K order _ (∅:Finset K) (by simpa only [Finset.card_empty,mul_zero] using (Fintype.card_pos (α:=K)))
    intro b _;rw [TraceSlices.read_eq,TraceSlices.sliceCount]
    simp only [TraceSlices.accepted,Function.comp_apply,same]
    cases c <;> simp [n]
  rw [TraceSlices.result,chosen]
  simp only [TraceSlices.accepted,same]
  cases c <;> simp [n,Nat.mul_div_cancel_left _ (Fintype.card_pos (α:=K))]
structure Job where
  w:ℕ
  C:Circuit (Fin w)
  s:ℕ
def code (a:Job):=ExplicitFile.word a.C
def named (a:Job):=Files.pair (code a) (bits a.s)
def compact (a:Job):=Files.pair (code a) (tally (cap a.s a.w))
def degree (a:Job):=FieldSize.hidden (cap a.s a.w) a.w
def d (a:Job):=degree a-1
def problem (a:Job):=Original.p a.C (d a)
def amount (a:Job):=Voting.FieldOrder.number (problem a)
def seen (a:Job):=(Voting.last_ (problem a)).seen
def answer (a:Job):=Voting.answer (problem a)
def predicate (a:Job) (x:X a.w):=a.C.eval (fun i=>bit (x i))

theorem degree_pos (a:Job):0<degree a:=(cap_pos ..).trans_le (Nat.le_max_left ..)
theorem exact_degree (a:Job):d a+1=degree a:=Nat.sub_add_cancel (degree_pos a)
theorem header:Prints named compact:=by
  let rank:=fun a:Job=>bits a.s
  let circuit:=fst_ code rank
  have width:=circuit.then_ (unaryHead Job.w (fun a=>Code.write a.C))
  exact circuit.both (prepared named Job.w Job.s width (snd_ code rank))
theorem scanner:TraceClock.Runs compact answer (fun a=>(2^degree a)^2):=by
  let u:=fun a:Job=>cap a.s a.w
  let param:=fun a:Job=>tally (u a)
  have C:=fst_ code param
  have w:=C.then_ (unaryHead Job.w (fun a=>Code.write a.C))
  have compute:=FieldSize.degree_file compact u Job.w (snd_ code param) w
  have deg:Prints compact (fun a=>tally (d a+1)):=compute.congr (fun a=>congrArg tally (exact_degree a).symm)
  obtain ⟨M,o,A,e,go⟩:=Original.from_source compact Job.w d Job.C C w deg
  exact ⟨M,o,A,e,fun a=>by simpa only [exact_degree] using go a⟩
theorem exact_count (a:Job) (promise:(spectrum (predicate a)).card≤a.s):
    amount a=TraceSlices.accepted a.C.eval:=by
  classical
  let p:=problem a
  letI : Fact (Irreducible (divisor p.m)):=⟨Original.modulus_ok (d a)⟩
  by_cases hw:0<a.w
  · have all_:(spectrum (predicate a)).card≤2^a.w:=
      Finset.card_le_univ (spectrum (predicate a)) |>.trans_eq (form_card a.w)
    apply Voting.FieldOrder.sparse p (effective a.s a.w) hw _ (le_min promise all_)
    change 2*(effective a.s a.w*(a.w-1))<2^(d a+1);rw [exact_degree];exact sufficient .. 
  · have uniq (x y:X a.w):x=y:=by funext i;have:=i.isLt;omega
    let f:=Voting.FieldOrder.predicate p
    have eq (z:X p.w):f z=f 0:=congrArg f (uniq z 0)
    change Voting.FieldOrder.number p=TraceSlices.accepted p.C.eval
    rw [Voting.FieldOrder.rescaled,←Voting.FieldOrder.accepted_inputs p]
    exact constant_result (Voting.FieldOrder.K p) (Voting.FieldOrder.ordering p) f (f 0) eq
theorem output (a:Job):answer a=Files.pair [seen a] (mask (a.w+1) (amount a)):=rfl
end Paper7.NormalBarrier.BinaryModulus.Physical.Spectral
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Spectral.scanner
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Spectral.exact_count
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Spectral.output

