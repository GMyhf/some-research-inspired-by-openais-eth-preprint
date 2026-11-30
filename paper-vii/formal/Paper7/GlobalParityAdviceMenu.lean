import Paper7.GlobalParityAdviceWords
import Paper7.GlobalParityMomentBatch
import Paper7.GlobalParityMomentOriginal
import Paper7.GlobalParityCommonAdvice

/-! One and the same advice file is read by a uniform request scheduler.
Each row is used once on every source word of its prescribed length.
The scheduler depends on neither a satisfying witness nor a choice of
row for the particular circuit. -/
noncomputable section
namespace Paper7.GlobalParityAdvice
open NativeDfsControl NativeDfsControl.Files GlobalParityBinaryTower GlobalParityOrdinary GlobalParityTrialBytes
open GlobalParityMoment GlobalParityRawSamples GlobalParityFourTrials PermissionFixedPhysicalMap
open QuadraticVerifier.RankReduction.Tape WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
structure Job where
  x:Input
  n:ℕ
  table:Fin (3*(x.1+1))→RawPair (trialLevel n)
def Job.file (q:Job):=Files.pair (tally q.n) (Files.pair (Fields.bits q.x) (flat q.table))
def Job.size (q:Job):=3*(q.x.1+1)
def Job.m (q:Job):=width (trialLevel q.n)
abbrev Candidate:=Σq:Job,Fin q.size
def frame (y:Candidate):=Files.pair y.1.file (tally y.2.val)
def selected (y:Candidate):=here y.1.x y.1.n (y.1.table y.2)
theorem header:Prints frame (fun y=>Fields.bits (src (selected y))):=by
  have job:Prints frame (fun y=>y.1.file):=(copy frame).first
  have idx:Prints frame (fun y=>tally y.2.val):=(copy frame).second
  have pins:Prints frame (fun y=>tally y.1.n):=job.first
  have payload:Prints frame (fun y=>Fields.bits y.1.x):=job.second.first
  have advice:Prints frame (fun y=>flat y.1.table):=job.second.second
  have m:Prints frame (fun y=>tally y.1.m):=dyadic_from frame (fun y=>y.1.n+1) (fun _=>Nat.zero_lt_succ _) pins.successor
  have two:Prints frame (fun y=>tally (2*y.1.m)):=product_from frame (fun _=>2) _ (constant frame (tally 2)) m
  have begin_:=product_from frame _ _ idx two
  have slice_:Prints frame (fun y=>block (y.1.table y.2)):=(read_interval frame _ _ _ begin_ two advice).congr (fun y=>part y.1.table y.2)
  apply query_frame frame (by decide:3≤123) (fun y=>values (trialLevel y.1.n) y.1.n y.1.x.1) _ _ (slice_.append payload)
  intro j;fin_cases j
  · exact m
  · exact payload.length_.congr (fun y=>congrArg tally List.length_ofFn)
  · exact pins
def record (f:SampleInput→Input) (q:Job) (j:ℕ):Word:=
  if h:j<q.size then Files.pair (Fields.bits (f (selected ⟨q,⟨j,h⟩⟩))) [] else []
def result (V:Verifier) (q:Job) (j:Fin q.size):Bool:=
  bit (answer (S V q.x q.n) (sampleEquiv (trialLevel q.n) (q.table j)))
theorem requested (V:Verifier):∃f:SampleInput→Input,
    Computes Job.file (fun q=>NativeDfsBatch.collected (record f q) q.size) ∧
    ∀(q:Job) (j:Fin q.size),leastBit (f (selected ⟨q,j⟩)) (result V q j):=by
  obtain ⟨f,pr,correct⟩:=queried V
  have each_:=header.computes.then_ ((costed _ _ pr).reindex selected)
  have tagged:Computes frame (fun y=>record f y.1 y.2.val):=
    (each_.both (constant frame []).computes).congr (fun y=>by rw [record,dif_pos y.2.isLt];rfl)
  have loop_:=Computes.batch Job.file Job.size (record f) (fun _=>Nat.mul_pos (by decide) (Nat.succ_pos _)) tagged
  have src_:Prints Job.file (fun q=>Fields.bits q.x):=(copy Job.file).second.first
  have L:Prints Job.file (fun q=>tally q.x.1):=src_.length_.congr (fun q=>congrArg tally List.length_ofFn)
  have size_:Prints Job.file (fun q=>tally q.size):=product_from _ (fun _=>3) _ (constant _ (tally 3)) L.successor
  refine ⟨f,((copy Job.file).both size_).computes.then_ loop_,?_⟩
  intro q j;exact observed _ (correct (selected ⟨q,j⟩))
#print axioms requested
end Paper7.GlobalParityAdvice
end
