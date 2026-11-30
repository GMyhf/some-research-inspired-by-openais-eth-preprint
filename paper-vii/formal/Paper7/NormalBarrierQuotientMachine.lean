import Paper7.NormalBarrierQuotientCappedCandidate
import Paper7.NormalBarrierQuotientRankedBounds

/-! Uniform NB2c recovery for the complete stated parameter domain.
The end user supplies only the original circuit and the unary rank cap.
One binary multitape machine produces the full quotient output on a
single run with the 4^r time and per-clock 2^r space bounds. Outside
the promise, a differing original input is an exact high-rank witness. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.Machine
open QuadraticVerifier RankReduction.Tape TraceSlices BinaryModulus.Physical WalshTape
open NativeDfsControl NativeDfsControl.Files CircuitEncoding CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def output : (x : Ranked.Job)→Output (Ranked.w x)
  | .inl a=>QuotientFile.result a
  | .inr a=>Capped.candidate a
def file (x : Ranked.Job) := QuotientFile.encode (output x)
def predicate (c : Circuit (Fin w)) := fun x : X w=>c.eval (fun i=>bit (x i))

def Minimum (C : X w→Bool) (o : Output w) : Prop :=
  o.rank=dimension C ∧ Function.Surjective (outputMap o) ∧ (∀x,outputBit o x=C x) ∧
    ∀ e (L : X w→ₗ[F]X e) (g : X e→Bool), C=g ∘ L → o.rank≤e

theorem rank_cap (x : Ranked.Job) : (output x).rank≤Ranked.r x := by
  cases x with
  | inl _=>rfl
  | inr a=>exact Capped.limited a

theorem minimal (x : Ranked.Job) (cap : dimension (Ranked.predicate x)≤Ranked.r x) : Minimum (Ranked.predicate x) (output x) := by
  cases x with
  | inl a=>exact QuotientFile.exact a cap
  | inr a=>
    change Minimum (Hidden.predicate a) (Capped.candidate a)
    rw [Capped.kept a cap];exact OriginalRecovery.correct a cap

theorem mismatch (x : Ranked.Job) : Ranked.r x<dimension (Ranked.predicate x) ↔ ∃v,outputBit (output x) v≠Ranked.predicate x v := by
  constructor
  · intro high;by_contra! eq_
    let o:=output x
    let g : X o.rank→Bool:=fun y=>o.truth[((numbered o.rank).symm y).val]
    have factor : Ranked.predicate x=g ∘ outputMap o := funext (fun v=>(eq_ v).symm)
    exact (Nat.not_le_of_lt high) ((smallest _ _ _ factor).trans (rank_cap x))
  · rintro ⟨v,wrong⟩;by_contra! low
    exact wrong ((minimal x low).2.2.1 v)

theorem flag : Prints Ranked.src (fun x=>[Ranked.mark x]) := by
  have field:=snd_ (fun x=>ExplicitFile.word (Ranked.C x)) (fun x=>tally (Ranked.r x))
  apply (field.ifEmpty (constant Ranked.src [false]) (constant Ranked.src [true])).congr
  intro x;simp only [tally,List.length_replicate,Ranked.mark];by_cases z:Ranked.r x=0 <;> simp [z,Nat.pos_iff_ne_zero]

theorem named : ScaledRounds.Runs Ranked.src file (fun x=>4^(Ranked.r x)) (fun x=>2^(Ranked.r x)) := by
  have L : Prints ZeroRank.source (fun a=>QuotientFile.encode (QuotientFile.result a)) :=
    ((constant ZeroRank.source []).both ((constant ZeroRank.source []).both ZeroRank.single_query)).congr
      (fun a=>(QuotientFile.constant_file _ _).symm)
  have left : ScaledRounds.Runs (Ranked.src∘Sum.inl) (file∘Sum.inl) (fun a : ZeroRank.Job=>4^(Ranked.r (.inl a))) (fun a=>2^(Ranked.r (.inl a))) :=
    ScaledRounds.polynomial L.computes
  have right : ScaledRounds.Runs (Ranked.src∘Sum.inr) (file∘Sum.inr) (fun a : Hidden.Job=>4^(Ranked.r (.inr a))) (fun a=>2^(Ranked.r (.inr a))) :=
    RankedBounds.schedule Capped.named
  apply ScaledRounds.partition Ranked.src file Ranked.mark (fun x=>4^(Ranked.r x)) (fun x=>2^(Ranked.r x)) (fun _=>by positivity) (fun _=>Nat.two_pow_pos _) flag Sum.inl Sum.inr left right
  intro x;cases x with
  | inl a=>exact Or.inl ⟨a,rfl,rfl⟩
  | inr a=>exact Or.inr ⟨a,rfl,decide_eq_true a.positive⟩

def Answer (r : ℕ) (C : X w→Bool) (o : Output w) : Prop :=
  o.rank≤r ∧ (dimension C≤r → Minimum C o) ∧
  ((∃ρ≤r,∃L:X w→ₗ[F]X ρ,∃g:X ρ→Bool,C=g ∘ L) → Minimum C o) ∧
  (r<dimension C ↔ ∃v,outputBit o v≠C v)

theorem answer (x : Ranked.Job) : Answer (Ranked.r x) (Ranked.predicate x) (output x) := by
  refine ⟨rank_cap x,minimal x,?_,mismatch x⟩
  rintro ⟨ρ,cap,L,g,e⟩;exact minimal x ((smallest _ L g e).trans cap)

theorem original : ∃M : Decider,∃port : Fin M.k,∃A e : ℕ,∀(w : ℕ) (c : Circuit (Fin w)) (r : ℕ), r≤w →
    let P:=A*(w+(Code.write c).length+1)^e
    ∃o : Output w,∃t≤4^r*P,
      FileCall.Returns M port (Fields.word (Files.pair (Code.write c) (tally r))) (Fields.word (QuotientFile.encode o)) t (2^r*P) ∧
      Answer r (predicate c) o := by
  obtain ⟨M,port,A,e,go⟩:=RankedBounds.bare named
  refine ⟨M,port,A,e,?_⟩;intro w c r bound
  by_cases pos:0<r
  · let x : Ranked.Job:=.inr ⟨w,c,r,pos,bound⟩
    obtain ⟨t,ct,done_⟩:=go x;exact ⟨output x,t,ct,done_,answer x⟩
  · have zero:r=0:=by omega
    subst r;let x : Ranked.Job:=.inl ⟨w,c⟩
    obtain ⟨t,ct,done_⟩:=go x;exact ⟨output x,t,ct,done_,answer x⟩

end Paper7.NormalBarrier.QuotientRecovery.Machine
#print axioms Paper7.NormalBarrier.QuotientRecovery.Machine.original
#print axioms Paper7.NormalBarrier.QuotientRecovery.Machine.mismatch

