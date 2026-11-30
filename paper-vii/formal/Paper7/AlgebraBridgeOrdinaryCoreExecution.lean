import Paper7.AlgebraBridgeOrdinaryCoreRunState

/-! A single fixed ordinary machine physically chooses its no-query
or one-query branch. The arbitrary numerical evaluator's actual time
appears once, additively; the same is true of its actual work space. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary.CorePlan
open NativeDfsControl NativeDfsControl.Files
open PermissionBridgeQuery (Query value)
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def oracleReply (q:Query):Word:=NativeBinary.encode (width q.n)
  (value q:FinitePrecision.Word (width q.n))

theorem RunJob.ordinary (D:Decider) (d:Fin D.k):∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,
    ∀p:RunJob,∀t W,
      (∀q,p.request=some q→FileCall.Returns D d (Fields.word (CoreQuery.raw q))
        (Fields.word (oracleReply q)) t W)→
      ∃u≤C*(p.raw.length+1)^e+t,
        FileCall.Returns Z o (Fields.word p.raw) (Fields.word p.result) u (C*(p.raw.length+1)^e+W):=by
  obtain ⟨L,l,A,a,left⟩:=NoJob.original
  obtain ⟨R,r,B,b,right⟩:=AskJob.ordinary D d
  let pay:=fun n:ℕ=>A*(n+1)^a+B*(n+1)^b
  have id_:PolyBound (fun n:ℕ=>n):=PolyBound.identity
  have c(k:ℕ):PolyBound (fun _:ℕ=>k):=PolyBound.constant k
  have np:=id_.add (c 1)
  have pp:PolyBound pay:=((c A).mul (np.pow a)).add ((c B).mul (np.pow b))
  have fee:PolyBound (fun n=>3*n+7+pay n):=(((c 3).mul id_).add (c 7)).add pp
  obtain ⟨C,e,bound⟩:=fee
  refine ⟨Choice.program L l R r,Choice.output L l R r,C,e,?_⟩
  intro p t W oracle
  let n:=p.raw.length
  have selected:∃s≤pay n+t,if p.request.isSome then
      FileCall.Returns R r (Fields.word p.raw) (Fields.word p.result) s (pay n+W)
    else FileCall.Returns L l (Fields.word p.raw) (Fields.word p.result) s (pay n+W):=by
    rcases p.cover with ⟨q,rfl⟩|⟨q,rfl⟩
    · rw [NoJob.no_request]
      obtain ⟨s,hs,ok⟩:=left q
      have cost:A*(q.raw.length+1)^a≤pay n:=by
        dsimp only [pay,n]
        rw [NoJob.job_raw]
        exact Nat.le_add_right ..
      refine ⟨s,by omega,?_⟩
      simpa only [Option.isSome_none,NoJob.job_raw,NoJob.job_result] using
        space_mono ok (cost.trans (Nat.le_add_right (pay n) W))
    · rw [AskJob.actual_request]
      obtain ⟨s,hs,ok⟩:=right q t W (oracle q.query rfl)
      have cost:B*(q.raw.length+1)^b≤pay n:=by
        dsimp only [pay,n]
        rw [AskJob.job_raw]
        exact Nat.le_add_left ..
      refine ⟨s,hs.trans (Nat.add_le_add_right cost t),?_⟩
      simpa only [Option.isSome_some,AskJob.job_raw,AskJob.job_result] using
        space_mono ok (Nat.add_le_add_right cost W)
  obtain ⟨s,hs,ok⟩:=selected
  have chosen:if Choice.Ports.observed (Fields.word p.raw) then
      FileCall.Returns R r (Fields.word p.raw) (Fields.word p.result) s (pay n+W)
    else FileCall.Returns L l (Fields.word p.raw) (Fields.word p.result) s (pay n+W):=by
    simpa only [RunJob.raw,Choice.observed_bit] using ok
  obtain ⟨u,hu,done_⟩:=Choice.selected L l R r (Fields.word p.raw) (Fields.word p.result) s (pay n+W) chosen
  have cap:3*n+7+pay n≤C*(n+1)^e:=bound n
  refine ⟨u,?_,space_mono done_ ?_⟩
  · change u≤C*(n+1)^e+t
    change u≤3*n+7+s at hu
    omega
  · change max (3*n+5) (pay n+W)≤C*(n+1)^e+W
    omega

end Paper7.PermissionBridgeOrdinary.CorePlan
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.RunJob.ordinary
