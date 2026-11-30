import Paper7.NormalBarrierTracePhysicalHiddenDegree
import Paper7.NativeDfsUnaryRecordList

/-! Positive-rank input: select precisely the least admissible binary
field size; construct its modulus, evaluate the original gate file and
return the whole Boolean count plus the weaker flat-detection answer. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.Hidden
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages CircuitEncoding
open QuadraticVerifier QuotientRecovery.BinaryBasis RankReduction.Tape TraceSlices
structure Job where
  w:ℕ
  C:Circuit (Fin w)
  r:ℕ
  positive:0<r
  bound:r≤w
def code (x:Job):=ExplicitFile.word x.C
def source (x:Job):=Files.pair (code x) (tally x.r)
def K (x:Job):=FieldSize.hidden x.r x.w
def d (x:Job):=K x-1
def problem (x:Job):=Original.p x.C (d x)
def amount (x:Job):=Voting.FieldOrder.number (problem x)
def seen (x:Job):=(Voting.last_ (problem x)).seen
def predicate (x:Job) (v:X x.w):=x.C.eval (fun i=>bit (v i))

theorem width_file:Prints source (fun x=>tally x.w):=
  (fst_ code (fun x=>tally x.r)).then_ (unaryHead Job.w (fun x=>Code.write x.C))
theorem Kpos (x:Job):0<K x:=x.positive.trans_le (Nat.le_max_left ..)
theorem exact_degree (x:Job):d x+1=K x:=Nat.sub_add_cancel (Kpos x)
theorem chosen (x:Job):2^x.r≤(2:ℕ)^K x ∧ 2*((2^x.r-1)*(x.w-1))<2^K x:=(FieldSize.exact ..).mp le_rfl
theorem raw:TraceClock.Runs source (fun x=>Voting.answer (problem x)) (fun x=>(2^K x)^2):=by
  have rank:=snd_ code (fun x:Job=>tally x.r)
  have sizes:=FieldSize.degree_file source Job.r Job.w rank width_file
  have degree:Prints source (fun x=>tally (d x+1)):=sizes.congr (fun x=>congrArg tally (exact_degree x).symm)
  obtain ⟨D,o,A,e,run_⟩:=Original.from_source source Job.w d Job.C (fst_ code (fun x=>tally x.r)) width_file degree
  exact ⟨D,o,A,e,fun x=>by simpa only [exact_degree] using run_ x⟩
theorem exact_count (x:Job) (promise:∃ρ≤x.r,∃L:X x.w→ₗ[F]X ρ,Function.Surjective L ∧ ∃g:X ρ→Bool,predicate x=g ∘ L):
    amount x=TraceSlices.accepted x.C.eval:=by
  let p:=problem x
  letI : Fact (Irreducible (divisor p.m)):=⟨Original.modulus_ok (d x)⟩
  exact Voting.FieldOrder.hidden p x.r (x.positive.trans_le x.bound) (by change 2*((2^x.r-1)*(x.w-1))<2^(d x+1);rw [exact_degree];exact (chosen x).2) promise
theorem flat (x:Job) (promise:(∃v,predicate x v=true)→∃ρ≤x.r,∃L:X x.w→ₗ[F]X ρ,
    Function.Surjective L ∧ ∃y,∀v,L v=y→predicate x v=true):
    seen x=true ↔ ∃v,x.C.eval v=true:=by
  let p:=problem x
  letI : Fact (Irreducible (divisor p.m)):=⟨Original.modulus_ok (d x)⟩
  apply Voting.FieldOrder.flat p x.r (x.positive.trans_le x.bound) _ promise
  change (2^x.r-1)*(x.w-1)<2^(d x+1)
  rw [exact_degree];have h:2*((2^x.r-1)*(x.w-1))<2^K x:=(chosen x).2;omega

theorem source_size (x:Job):(source x).length≤4*(x.w+(Code.write x.C).length+1):=by
  rw [source,NativeDfsLeaf.Product.pair_size]
  simp only [code,ExplicitFile.word,List.length_append,ResidueSegments.unary_length,tally,List.length_replicate]
  have:=x.bound;omega

theorem original:∃M:Decider,∃o:Fin M.k,∃C e:ℕ,∀x:Job,
    let P:=C*(x.w+(Code.write x.C).length+1)^e
    ∃t≤4^x.r*P,FileCall.Returns M o (Fields.word (source x))
      (Fields.word (Files.pair [seen x] (mask (x.w+1) (amount x)))) t P:=by
  obtain ⟨M,o,A,a,run_⟩:=raw
  have poly:PolyBound (fun n=>16*(n+1)^2*(A*(4*(n+1)+1)^a)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,paid⟩:=poly;refine ⟨M,o,C,e,?_⟩;intro x
  let N:=x.w+(Code.write x.C).length;let P:=A*((source x).length+1)^a
  let S:=A*(4*(N+1)+1)^a
  have cp:P≤S:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (source_size x)) _)
  obtain ⟨t,ct,ok⟩:=run_ x
  have cap:16*(N+1)^2*S≤C*(N+1)^e:=paid N
  have w:x.w+1≤N+1:=by dsimp only [N];omega
  have q:2^K x≤4*(N+1)*2^x.r:=(FieldSize.field_bound ..).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 w))
  have identity:((2:ℕ)^x.r)^2=4^x.r:=by rw [←pow_mul,mul_comm,pow_mul];rfl
  have full:t≤4^x.r*(C*(N+1)^e):=calc
    t≤(2^K x)^2*P:=ct
    _≤(4*(N+1)*2^x.r)^2*S:=Nat.mul_le_mul (Nat.pow_le_pow_left q _) cp
    _=4^x.r*(16*(N+1)^2*S):=by rw [Nat.mul_pow,identity];ring
    _≤4^x.r*(C*(N+1)^e):=Nat.mul_le_mul_left _ cap
  have big:S≤16*(N+1)^2*S:=Nat.le_mul_of_pos_left _ (by positivity)
  exact ⟨t,full,space_mono ok (cp.trans (big.trans cap))⟩
end Paper7.NormalBarrier.BinaryModulus.Physical.Hidden
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Hidden.original
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Hidden.exact_count
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Hidden.flat

