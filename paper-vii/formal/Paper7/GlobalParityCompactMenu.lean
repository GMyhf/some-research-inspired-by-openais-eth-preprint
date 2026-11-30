import Paper7.GlobalParityCompactObservations

/-! The first request tests total parity. Exactly one further request
per original input pin tests its coordinate parity. The public input,
witness width and actual loop counter generate all query files. -/
noncomputable section
namespace Paper7.GlobalParityMoment
set_option maxHeartbeats 900000
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages PermissionFixedPhysicalMap
open QuadraticVerifier.RankReduction.Tape WordSimulation.MultiTape CounterCode.Stmt.Emitter
def Compact.file (q:Compact):=Files.pair (tally q.n) (Fields.bits q.x)
abbrev CompactIndex:=Σq:Compact,Fin (q.n+1)
def cSource (z:CompactIndex):=Files.pair z.1.file (tally z.2.val)
def cProbe (z:CompactIndex):=compactProbe z.1 z.2
theorem probefields (z:CompactIndex): (cProbe z).x=z.1.x ∧ (cProbe z).n=z.1.n ∧
    (cProbe z).j=1-(1-z.2.val) ∧ (cProbe z).a.val=z.2.val-1:=by
  obtain ⟨q,j⟩:=z;induction j using Fin.cases with
  | zero=>exact ⟨rfl,rfl,rfl,rfl⟩
  | succ j=>
    refine ⟨rfl,rfl,?_,rfl⟩;change 1=1-(1-(j.val+1));omega
theorem compact_index_file:Prints cSource (fun z=>Fields.bits (requestInput (cProbe z))):=by
  have orig:Prints cSource (fun z=>z.1.file):=(copy cSource).first
  have width_:Prints cSource (fun z=>tally z.1.n):=orig.first
  have rank:Prints cSource (fun z=>tally z.2.val):=(copy cSource).second
  apply prepared cSource cProbe
  · exact orig.second.congr (fun z=>congrArg Fields.bits (probefields z).1.symm)
  · exact width_.congr (fun z=>congrArg tally (probefields z).2.1.symm)
  · apply (op2 cSource _ _ rank rank ((Term.constant 1).minus ((Term.constant 1).minus (.var 0)))).congr
    intro z;exact congrArg tally (probefields z).2.2.1.symm
  · apply (op2 cSource _ _ rank rank ((Term.var 0).minus (.constant 1))).congr
    intro z;exact congrArg tally (probefields z).2.2.2.symm
def compactPart (f:Probe→Input) (q:Compact) (j:ℕ):Word:=
  if h:j<q.n+1 then Files.pair (Fields.bits (f (compactProbe q ⟨j,h⟩))) [] else []
theorem small_queries (V:Verifier):∃f:Probe→Input,
    (∀(q:Compact) (j:Fin (q.n+1)),leastBit (f (compactProbe q j)) (bit (reading V q j))) ∧
    Computes Compact.file (fun q=>Fields.bits (f (compactProbe q 0))) ∧
    Computes Compact.file (fun q=>NativeDfsBatch.collected (compactPart f q) (q.n+1)):=by
  obtain ⟨f,files,outputs,_⟩:=menu V
  have each_:Computes cSource (fun z=>Fields.bits (f (cProbe z))):=
    compact_index_file.computes.then_ ((costed _ _ files).reindex cProbe)
  have one:Computes Compact.file (fun q=>Fields.bits (f (compactProbe q 0))):=
    ((copy Compact.file).both (constant _ (tally 0))).computes.then_ (each_.reindex (fun q:Compact=>(⟨q,0⟩:CompactIndex)))
  have pair_:Computes cSource (fun z=>compactPart f z.1 z.2.val):=
    (each_.both (constant cSource []).computes).congr (fun z=>by rw [compactPart,dif_pos z.2.isLt];rfl)
  have many_:=Computes.batch Compact.file (fun q=>q.n+1) (compactPart f) (fun _=>Nat.succ_pos _) pair_
  have size_:= (copy Compact.file).first
  have limit:Prints Compact.file (fun q=>tally (q.n+1)):=op2 _ _ _ size_ size_ ((Term.var 0).plus (.constant 1))
  refine ⟨f,?_,one,((copy Compact.file).both limit).computes.then_ many_⟩
  intro q j
  induction j using Fin.cases with
  | zero=>exact observed _ (outputs _)
  | succ j=>exact observed _ (outputs _)
#print axioms small_queries
end Paper7.GlobalParityMoment
end
