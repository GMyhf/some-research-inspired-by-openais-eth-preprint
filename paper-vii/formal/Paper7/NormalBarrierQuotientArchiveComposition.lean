import Paper7.NormalBarrierQuotientWinnerRun
import Paper7.NormalBarrierTracePhysicalHidden
import Paper7.NormalBarrierTracePhysicalBare

/-! Time- and space-factor bounds compose across a short intermediate
archive.  The positive rank input constructs its irreducible modulus on
the actual tapes prior to any slice search. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.ScaledRounds
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem after_short {α : Type} {src mid out : α→Word} {f T W : α→ℕ}
    (p : TraceClock.Runs src mid f) (q : Runs mid out T W)
    (clock : ∀x,0<T x) (room : ∀x,0<W x) (within : ∀x,f x≤T x)
    (H h : ℕ) (size_ : ∀x,(mid x).length≤H*((src x).length+1)^h) : Runs src out T W := by
  obtain ⟨D,o,A,a,first⟩ := p;obtain ⟨M,m,B,b,second⟩ := q
  have poly : PolyBound (fun n=>A*(n+1)^a+1+B*(H*(n+1)^h+1)^b) := by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,c,total⟩ := poly;refine ⟨call D o M,Preparation.slot o m,C,c,?_⟩;intro x
  let N := (src x).length
  let I := A*(N+1)^a
  let J := B*((mid x).length+1)^b
  let S := C*(N+1)^c
  obtain ⟨t,ct,pre⟩ := first x;obtain ⟨u,cu,post⟩ := second x
  obtain ⟨v,cv,ret⟩ := FileCall.executed D o M m _ _ _ t u I (W x*J) pre post
  have upper : J≤B*(H*(N+1)^h+1)^b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (size_ x)) b)
  have cap : I+1+J≤S := (Nat.add_le_add_left upper _).trans (total N)
  have sum_ : v≤T x*S := calc
    v≤t+1+u := cv
    _≤T x*I+T x*1+T x*J := Nat.add_le_add (Nat.add_le_add (ct.trans (Nat.mul_le_mul_right _ (within x))) (by simpa using clock x)) cu
    _≤T x*S := by rw [←Nat.mul_add,←Nat.mul_add];exact Nat.mul_le_mul_left _ cap
  have space : max I (W x*J)≤W x*S := max_le ((show I≤S by omega).trans (Nat.le_mul_of_pos_left _ (room x)))
    (Nat.mul_le_mul_left _ (by omega))
  exact ⟨v,sum_,space_mono ret space⟩

end Paper7.NormalBarrier.QuotientRecovery.ScaledRounds
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.FromRank
open BinaryModulus BinaryModulus.Physical BinaryModulus.Physical.Voting
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open SliceScore

def ar (x : Hidden.Job) : Archive := ⟨Hidden.problem x,Original.modulus_ok (Hidden.d x)⟩
def source_ (x : Hidden.Job) := Hidden.source x

theorem degree_eq (x : Hidden.Job) : degree (ar x)=Hidden.K x := Hidden.exact_degree x
theorem archive : TraceClock.Runs source_ (fun x=>ChooseSlice.hdr (ar x))
    (fun x=>2^(Hidden.K x+Hidden.K x/2)) := by
  let k := Hidden.K
  let bits := fun x=>RawTape.bits (Original.modulus (Hidden.d x))
  let code_ := fun x : Hidden.Job=>ExplicitFile.word x.C
  let W := fun x : Hidden.Job=>tally x.w
  have rank_ := snd_ Hidden.code (fun x : Hidden.Job=>tally x.r)
  have dk : Prints source_ (fun x=>tally (k x)) := FieldSize.degree_file source_ Hidden.Job.r Hidden.Job.w rank_ Hidden.width_file
  obtain ⟨D,o,A,e,modulus⟩ := Original.modulus_steps
  have prep : TraceClock.Runs (fun x=>tally (k x)) bits (fun x=>2^(k x+k x/2)) :=
    ⟨D,o,A,e,fun x=>by simpa only [Hidden.exact_degree] using modulus (Hidden.d x)⟩
  let saved := fun x=>Files.pair (bits x) (source_ x)
  have input := snd_ bits source_
  have code : Prints saved code_ := input.then_ (fst_ Hidden.code (fun x=>tally x.r))
  have ww : Prints saved W := input.then_ Hidden.width_file
  have post : Prints saved (fun x=>ChooseSlice.hdr (ar x)) := code.both (ww.both (fst_ bits source_))
  obtain ⟨B,b,bd⟩ := dk.size_bound
  apply TraceClock.around (fun x=>Nat.two_pow_pos _) dk prep post B b
  intro x
  dsimp only [bits]
  rw [RawTape.bits_length,Hidden.exact_degree]
  simpa only [tally,List.length_replicate] using bd x

theorem arc_size : ∃A e : ℕ,∀x : Hidden.Job,(ChooseSlice.hdr (ar x)).length≤A*((source_ x).length+1)^e := by
  have rank_ := snd_ Hidden.code (fun x : Hidden.Job=>tally x.r)
  have dk : Prints source_ (fun x=>tally (Hidden.K x)) := FieldSize.degree_file source_ Hidden.Job.r Hidden.Job.w rank_ Hidden.width_file
  obtain ⟨A,a,small⟩ := dk.size_bound
  have p : PolyBound (fun n=>2*n+2*n+A*(n+1)^a+2) := by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,e,bill⟩ := p
  refine ⟨K,e,?_⟩;intro x
  let n := (source_ x).length
  have d : Hidden.K x≤A*(n+1)^a := by simpa only [tally,List.length_replicate] using small x
  have c : (ExplicitFile.word x.C).length≤n := by
    change _ ≤ (Files.pair (ExplicitFile.word x.C) (tally x.r)).length
    rw [NativeDfsLeaf.Product.pair_size];omega
  have w : x.w≤n := by
    change _ ≤ (Files.pair (ExplicitFile.word x.C) (tally x.r)).length
    rw [NativeDfsLeaf.Product.pair_size,ExplicitFile.word,List.length_append,ResidueSegments.unary_length];omega
  change (Files.pair (ExplicitFile.word x.C) (Files.pair (tally x.w) (RawTape.bits (Original.modulus (Hidden.d x))))).length ≤ _
  simp only [NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,RawTape.bits_length,Hidden.exact_degree]
  exact (show _≤2*n+2*n+A*(n+1)^a+2 by omega).trans (bill n)

theorem with_archive {out : Hidden.Job→Word}
    (run_ : ScaledRounds.Runs (fun x=>ChooseSlice.hdr (ar x)) out (fun x=>(2^Hidden.K x)^2) (fun x=>2^Hidden.K x)) :
    ScaledRounds.Runs source_ out (fun x=>(2^Hidden.K x)^2) (fun x=>2^Hidden.K x) := by
  obtain ⟨B,b,small⟩ := arc_size
  apply ScaledRounds.after_short archive run_ (fun x=>by positivity) (fun x=>Nat.two_pow_pos _) _ B b small
  intro x
  rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.FromRank

#print axioms Paper7.NormalBarrier.QuotientRecovery.ScaledRounds.after_short
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.FromRank.with_archive
