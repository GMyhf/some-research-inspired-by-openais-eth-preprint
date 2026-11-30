import Paper7.NormalBarrierTracePhysicalZero
import Paper7.NormalBarrierTracePhysicalBare
/-! One fixed ordinary machine handles both rank branches from the naked
topological circuit file and the rank cap. The zero branch evaluates once. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.Ranked
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages CircuitEncoding
open QuadraticVerifier QuotientRecovery.BinaryBasis RankReduction.Tape TraceSlices FiniteControl
abbrev Job:=ZeroRank.Job⊕Hidden.Job
def w:Job→ℕ:=Sum.elim ZeroRank.Job.w Hidden.Job.w
def C:(x:Job)→Circuit (Fin (w x))
  | .inl a=>a.C
  | .inr a=>a.C
def r:Job→ℕ:=Sum.elim (fun _=>0) Hidden.Job.r
def seen:Job→Bool:=Sum.elim ZeroRank.value Hidden.seen
def amount:Job→ℕ:=Sum.elim ZeroRank.amount Hidden.amount
def predicate (a:Job) (v:X (w a)):= (C a).eval (fun i=>bit (v i))
def answer (a:Job):=Files.pair [seen a] (mask (w a+1) (amount a))
def src (a:Job):=Files.pair (ExplicitFile.word (C a)) (tally (r a))
def source (a:Job):=Files.pair (Code.write (C a)) (tally (r a))
def mark (x:Job):=decide (0<r x)

theorem positive:TraceClock.Runs (src∘Sum.inr) (answer∘Sum.inr) (fun x:Hidden.Job=>4^x.r):=by
  obtain ⟨D,o,A,e,go⟩:=Hidden.original
  refine ⟨D,o,A,e,?_⟩;intro x
  obtain ⟨t,ht,ret⟩:=go x
  have size:x.w+(Code.write x.C).length≤(src (.inr x)).length:=by
    change _≤(Files.pair (ExplicitFile.word x.C) (tally x.r)).length
    simp only [NativeDfsLeaf.Product.pair_size,ExplicitFile.word,List.length_append,ResidueSegments.unary_length]
    omega
  have cost:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.succ_le_succ size) e)
  exact ⟨t,ht.trans (Nat.mul_le_mul_left _ cost),space_mono ret cost⟩

theorem named:TraceClock.Runs src answer (fun x=>4^(r x)):=by
  have flag:Prints src (fun x=>[mark x]):=by
    have field:=snd_ (fun x=>ExplicitFile.word (C x)) (fun x=>tally (r x))
    apply (field.ifEmpty (constant src [false]) (constant src [true])).congr;intro x
    simp only [tally,List.length_replicate,mark]
    by_cases z:r x=0 <;> simp [z,Nat.pos_iff_ne_zero]
  have left:TraceClock.Runs (src∘Sum.inl) (answer∘Sum.inl) (fun x:ZeroRank.Job=>4^(r (.inl x))):=
    TraceClock.ordinary ZeroRank.file
  apply TraceClock.partition src answer mark (fun x=>4^(r x)) (fun _=>by positivity) flag Sum.inl Sum.inr left positive
  intro x;cases x with
  | inl a=>exact Or.inl ⟨a,rfl,rfl⟩
  | inr a=>exact Or.inr ⟨a,rfl,decide_eq_true a.positive⟩

theorem original:∃M:Decider,∃o:Fin M.k,∃A e:ℕ,∀x:Job,
    let P:=A*(w x+(Code.write (C x)).length+1)^e
    ∃t≤4^(r x)*P,FileCall.Returns M o (Fields.word (source x)) (Fields.word (answer x)) t P:=by
  obtain ⟨D,o,A,a,go⟩:=Bare.solve w C (fun x=>tally (r x)) answer (fun x=>4^(r x)) (fun _=>by positivity) named
  have poly:PolyBound (fun n=>A*(2*(n+1))^a):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨G,g,bill⟩:=poly;refine ⟨D,o,G,g,?_⟩;intro x
  let n:=w x+(Code.write (C x)).length
  have bound:r x≤w x:=by
    cases x with
    | inl a=>exact Nat.zero_le _
    | inr a=>exact a.bound
  have small:n+(tally (r x)).length+1≤2*(n+1):=by rw [tally,List.length_replicate];dsimp only [n];omega
  have cost: A*(n+(tally (r x)).length+1)^a≤G*(n+1)^g:=(Nat.mul_le_mul_left A (Nat.pow_le_pow_left small a)).trans (bill n)
  obtain ⟨t,ht,ok⟩:=go x;exact ⟨t,ht.trans (Nat.mul_le_mul_left _ cost),space_mono ok cost⟩
theorem exact_count (x:Job) (promise:∃ρ≤r x,∃L:X (w x)→ₗ[F]X ρ,
    Function.Surjective L ∧ ∃g:X ρ→Bool,predicate x=g ∘ L):amount x=TraceSlices.accepted (C x).eval:=by
  cases x with
  | inl a=>exact ZeroRank.exact_count a promise
  | inr a=>exact Hidden.exact_count a promise
theorem flat (x:Job) (promise:(∃v,predicate x v=true)→∃ρ≤r x,∃L:X (w x)→ₗ[F]X ρ,
    Function.Surjective L ∧ ∃y,∀v,L v=y→predicate x v=true):
    seen x=true ↔ ∃v,(C x).eval v=true:=by
  cases x with
  | inl a=>exact ZeroRank.flat a promise
  | inr a=>exact Hidden.flat a promise
def input (c:Circuit (Fin n)) (cap:ℕ) (bound:cap≤n):Job:=
  if h:0<cap then .inr ⟨n,c,cap,h,bound⟩ else .inl ⟨n,c⟩
theorem source_input (c:Circuit (Fin n)) (cap:ℕ) (bound:cap≤n):
    source (input c cap bound)=Files.pair (Code.write c) (tally cap):=by
  unfold input;split
  · rfl
  · rename_i h;have z:cap=0:=by omega
    subst cap;rfl
end Paper7.NormalBarrier.BinaryModulus.Physical.Ranked
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Ranked.original
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Ranked.exact_count
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Ranked.flat
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.Ranked.source_input

