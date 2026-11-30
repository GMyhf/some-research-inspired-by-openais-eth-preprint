import Paper7.NormalBarrierQuotientWalshDoubleRun

/-! One ordinary run measures a trace slice of an original circuit.
The only inputs besides the unaugmented gate list are the small arity,
field modulus and fixed field element of this subroutine. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.SliceScore
open QuadraticVerifier CircuitLanguages CircuitLanguages.Preparation ReductionLanguages CircuitEncoding
open BinaryModulus BinaryModulus.Physical BinaryModulus.Physical.Voting NativeDfsControl

structure Archive where
  p : Problem
  field : Irreducible (divisor p.m)
instance (a : Archive) : Fact (Irreducible (divisor a.p.m)) := ⟨a.field⟩

def src (a : Archive) (b : ℕ) := Slice.tag_ (slice_ a.p b)
def raw (a : Archive) (b : ℕ) := Slice.Table.bare (slice_ a.p b)
def score (a : Archive) (b : ℕ) := PeriodTest.score (Coordinates.form_ a.p b)
def degree (a : Archive) := k a.p
def rank (a : Archive) (b : ℕ) := TraceSlices.dimension (Coordinates.form_ a.p b)

theorem size (a : Archive) (b : ℕ) : (score a b).length=2*(degree a-rank a b+1)+1 :=
  PeriodTest.size ..
theorem score_size (a : Archive) (b : ℕ) : (score a b).length≤2*(degree a+1)+1 := by rw [size];omega
theorem rank_le (a : Archive) (b : ℕ) : rank a b≤degree a := by
  have eq_ := (TraceSlices.periods (Coordinates.form_ a.p b)).finrank_quotient_add_finrank (R:=F)
  rw [show Module.finrank F (X (k a.p))=k a.p from Module.finrank_fin_fun F] at eq_
  change TraceSlices.dimension (Coordinates.form_ a.p b)≤k a.p
  unfold TraceSlices.dimension;omega

theorem join (a : Archive) (b : ℕ) :
    let h := Coordinates.form_ a.p b
    Loader.source h = Fields.word (Slice.Table.packet (slice_ a.p b)) := by
  dsimp only
  rw [Loader.source,Loader.packet_eq,←Coordinates.source];rfl

theorem named : ∃D : Decider, ∃o : Fin D.k, ∃A e : ℕ, ∀ (a : Archive) (b : ℕ),
    let P := 2^degree a*(A*((src a b).length+1)^e)
    ∃t≤P, FileCall.Returns D o (Fields.word (src a b)) (Fields.word (score a b)) t P := by
  obtain ⟨U,u,A,a,table_⟩ := Slice.Table.framed
  have poly : PolyBound (fun n => A*(n+1)^a+1+(400*(n+2)^2+300)) := by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.pow | apply PolyBound.mul
  obtain ⟨K,e,bill⟩ := poly
  refine ⟨call U u ScoreMachine.device,Preparation.slot u ScoreMachine.port,K,e,?_⟩;intro ar b
  let n := (src ar b).length
  let d := degree ar
  let q := 2^d
  let P := q*(K*(n+1)^e)
  obtain ⟨t,ct,first⟩ := table_ (slice_ ar.p b)
  obtain ⟨v,cv,second⟩ := ScoreMachine.run_score (Coordinates.form_ ar.p b)
  rw [join ar b] at second
  obtain ⟨z,cz,run_⟩ := FileCall.executed U u ScoreMachine.device ScoreMachine.port _ _ _ t v _ _ first second
  have dk : d≤n := Slice.degree_le (slice_ ar.p b)
  have qp : 0<q := Nat.two_pow_pos _
  have cost : ScoreMachine.price d≤q*(400*(n+2)^2+300) := (ScoreMachine.budget d).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 400 (Nat.pow_le_pow_left (Nat.add_le_add_right dk 2) 2)) 300))
  change t≤q*(A*(n+1)^a) at ct
  change v≤ScoreMachine.price d at cv
  have cap : q*(A*(n+1)^a)+1+ScoreMachine.price d≤P := calc
    _ ≤ q*(A*(n+1)^a)+q*1+q*(400*(n+2)^2+300) := by omega
    _ ≤ P := by rw [←Nat.mul_add,←Nat.mul_add];exact Nat.mul_le_mul_left q (bill n)
  exact ⟨z,by change z≤P;omega,Files.space_mono run_ (by change max (q*(A*(n+1)^a)) (ScoreMachine.price d)≤P;omega)⟩

theorem original : ∃D : Decider, ∃o : Fin D.k, ∃A e : ℕ, ∀ (a : Archive) (b : ℕ),
    let n := a.p.w+(Code.write a.p.C).length+(Slice.Table.knobs (slice_ a.p b)).length
    let P := 2^degree a*(A*(n+1)^e)
    ∃t≤P, FileCall.Returns D o (Fields.word (raw a b)) (Fields.word (score a b)) t P := by
  obtain ⟨U,u,A,a,table_⟩ := Slice.Table.original
  have poly : PolyBound (fun n => A*(n+1)^a+1+(400*(n+2)^2+300)) := by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.pow | apply PolyBound.mul
  obtain ⟨K,e,bill⟩ := poly
  refine ⟨call U u ScoreMachine.device,Preparation.slot u ScoreMachine.port,K,e,?_⟩;intro ar b
  let ctx := slice_ ar.p b
  let n := ar.p.w+(Code.write ar.p.C).length+(Slice.Table.knobs ctx).length
  let d := degree ar
  let q := 2^d
  let P := q*(K*(n+1)^e)
  obtain ⟨t,ct,first⟩ := table_ ctx
  obtain ⟨v,cv,second⟩ := ScoreMachine.run_score (Coordinates.form_ ar.p b)
  rw [join ar b] at second
  obtain ⟨z,cz,run_⟩ := FileCall.executed U u ScoreMachine.device ScoreMachine.port _ _ _ t v _ _ first second
  have dk : d≤n := by
    dsimp only [n,Slice.Table.knobs,ctx,slice_,d,degree]
    simp only [NativeDfsLeaf.Product.pair_size,RawTape.bits_length];unfold k;omega
  have qp : 0<q := Nat.two_pow_pos _
  have cost : ScoreMachine.price d≤q*(400*(n+2)^2+300) := (ScoreMachine.budget d).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 400 (Nat.pow_le_pow_left (Nat.add_le_add_right dk 2) 2)) 300))
  change t≤q*(A*(n+1)^a) at ct
  change v≤ScoreMachine.price d at cv
  have cap : q*(A*(n+1)^a)+1+ScoreMachine.price d≤P := calc
    _ ≤ q*(A*(n+1)^a)+q*1+q*(400*(n+2)^2+300) := by omega
    _ ≤ P := by rw [←Nat.mul_add,←Nat.mul_add];exact Nat.mul_le_mul_left q (bill n)
  exact ⟨z,by change z≤P;omega,Files.space_mono run_ (by change max (q*(A*(n+1)^a)) (ScoreMachine.price d)≤P;omega)⟩

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.SliceScore

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.SliceScore.named
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.SliceScore.original
