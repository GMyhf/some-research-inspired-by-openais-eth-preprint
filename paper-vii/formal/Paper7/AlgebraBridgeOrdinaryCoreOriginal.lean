import Paper7.AlgebraBridgeOrdinaryCoreExecution

/-! The complete original graph-only smaller-core algorithm. The
single fixed machine starts from the graph and budget, constructs its
own plan, executes only its selected branch, and returns the exact
binary count. All additional time and space are polynomial, while the
ordinary smaller endpoint solver is charged once at its true cost. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary.CorePlan
open NativeDfsControl NativeDfsControl.Files
open PermissionBridgeQuery (Query Plan arity answer value)
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

namespace Source
theorem ordinary (D:Decider) (d:Fin D.k):∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,
    ∀p:Source,∀t W,
      (∀q,p.job.request=some q→FileCall.Returns D d (Fields.word (CoreQuery.raw q))
        (Fields.word (oracleReply q)) t W)→
      ∃u≤C*(p.raw.length+1)^e+t,
        FileCall.Returns Z o (Fields.word p.raw) (Fields.word p.job.result) u (C*(p.raw.length+1)^e+W):=by
  obtain ⟨R,r,B,b,work⟩:=RunJob.ordinary D d
  have post:Prints (fun p:Source=>pair p.job.result p.raw) (fun p=>p.job.result):=(copy _).first
  obtain ⟨Z,o,A,a,run_⟩:=callback job_file post R r
  have id_:PolyBound (fun n:ℕ=>n):=PolyBound.identity
  have c(k:ℕ):PolyBound (fun _:ℕ=>k):=PolyBound.constant k
  have sq:PolyBound (fun n:ℕ=>(n+1)^2):=(id_.add (c 1)).pow 2
  have fee:PolyBound (fun n=>A*(n+4*(n+1)^2+1)^a+B*(25*(n+1)^2+1)^b):=
    ((c A).mul (((id_.add ((c 4).mul sq)).add (c 1)).pow a)).add
      ((c B).mul ((((c 25).mul sq).add (c 1)).pow b))
  obtain ⟨C,e,bound⟩:=fee
  refine ⟨Z,o,C,e,?_⟩
  intro p t W oracle
  obtain ⟨s,hs,mid⟩:=work p.job t W oracle
  obtain ⟨u,hu,done_⟩:=run_ p s (B*(p.job.raw.length+1)^b+W) mid
  have input:=p.job_size
  have output:=p.result_size
  have qfee:B*(p.job.raw.length+1)^b≤B*(25*(p.raw.length+1)^2+1)^b:=
    Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.succ_le_succ input) b)
  have shell:A*(p.raw.length+p.job.result.length+1)^a≤A*(p.raw.length+4*(p.raw.length+1)^2+1)^a:=
    Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) a)
  have cap:=bound p.raw.length
  dsimp only at cap
  refine ⟨u,?_,space_mono done_ ?_⟩
  · omega
  · omega

theorem request_bound (p:Source) (q:Query) (yes:p.job.request=some q):q.n≤p.limit ∧ q.n≤p.base.graph.n:=by
  change p.prepared.bind Plan.request=some q at yes
  cases h:p.prepared with
  | none=>rw [h] at yes;cases yes
  | some s=>
    rw [h] at yes
    change s.request=some q at yes
    have size:arity s=q.n:=by unfold arity;rw [yes];rfl
    have bounds:=p.prepared_bound s h
    exact ⟨size ▸ bounds.1,size ▸ bounds.2.1⟩

theorem accepted_result (p:Source) (q:Plan) (yes:p.prepared=some q):
    p.job.result=reply (width p.base.graph.n) (some (Nat.card (PermissionBridgeCycles.Cycles p.base.graph.edge))):=by
  change reply (width p.base.graph.n) (p.prepared.map (fun q=>answer q value))=_
  rw [yes,Option.map_some,p.prepared_sound q yes]

theorem complete_result (p:Source) (u v:Fin p.base.graph.n) (present:p.base.graph.edge u v=true)
    (level:Fin p.base.graph.n→ℕ) (bad:Fin p.base.graph.n→Bool)
    (law:PermissionBridgeMarked.Partial (PermissionBridgeReach.delete p.base.graph.edge u v) level bad)
    (varies:∃b,level b≠level v) (budget:PermissionBridgeMarked.mass bad≤p.limit):
    p.job.result=reply (width p.base.graph.n) (some (Nat.card (PermissionBridgeCycles.Cycles p.base.graph.edge))):=by
  obtain ⟨q,yes,_,_⟩:=p.prepared_complete u v present level bad law varies budget
  exact p.accepted_result q yes

theorem answer_fits (p:Source):Nat.card (PermissionBridgeCycles.Cycles p.base.graph.edge)<2^width p.base.graph.n:=by
  rw [←PermissionBridgeBrute.cycle_count p.base.graph.edge p.base.root]
  exact p.base.cycle_fits

end Source
end Paper7.PermissionBridgeOrdinary.CorePlan
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.Source.ordinary
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.Source.request_bound
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.Source.complete_result
