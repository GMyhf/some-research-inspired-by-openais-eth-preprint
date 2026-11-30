import Paper7.AlgebraBridgeOrdinaryCoreCall
import Paper7.AlgebraBridgeOrdinaryCoreNoCall

/-! A physically tagged plan chooses exactly zero or one numerical
query. Both tags and the complete saved plan are computed from the
original graph; no branch outcome is an input certificate. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary.CorePlan
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers
open PermissionBridgeQuery (Plan Query arity answer value known)

structure RunJob where
  total:ℕ
  prepared:Option Plan
  bounded:∀q,prepared=some q→arity q≤total

namespace RunJob
def request (p:RunJob):Option Query:=p.prepared.bind Plan.request
def raw (p:RunJob):Word:=p.request.isSome::stateSource (p.total,p.prepared)
def result (p:RunJob):Word:=reply (width p.total) (p.prepared.map (fun q=>answer q value))
end RunJob

def NoJob.job (p:NoJob):RunJob:=⟨p.total,p.value.map known,by
  intro q h
  cases eq:p.value with
  | none=>rw [eq] at h;cases h
  | some k=>
    have same:known k=q:=by simpa only [eq,Option.map_some,Option.some.injEq] using h
    rw [←same]
    exact Nat.zero_le _⟩

theorem NoJob.job_raw (p:NoJob):p.job.raw=p.raw:=by rcases p with ⟨N,v⟩;cases v <;>rfl
theorem NoJob.job_result (p:NoJob):p.job.result=p.result:=by
  cases h:p.value <;>simp [RunJob.result,NoJob.job,NoJob.result,h,answer,known]
theorem NoJob.no_request (p:NoJob):p.job.request=none:=by rcases p with ⟨N,v⟩;cases v <;>rfl

def AskJob.job (p:AskJob):RunJob:=⟨p.total,some p.plan,by
  intro q h
  obtain rfl:=Option.some.inj h
  exact p.bounded⟩
theorem AskJob.job_raw (p:AskJob):p.job.raw=p.raw:=rfl
theorem AskJob.job_result (p:AskJob):p.job.result=p.result:=rfl
theorem AskJob.actual_request (p:AskJob):p.job.request=some p.query:=rfl

theorem RunJob.cover (p:RunJob):
    (∃q:NoJob,p=q.job) ∨ ∃q:AskJob,p=q.job:=by
  rcases p with ⟨N,v,h⟩
  cases v with
  | none=>exact .inl ⟨⟨N,none⟩,rfl⟩
  | some q=>
    rcases q with ⟨f,r⟩
    cases r with
    | none=>exact .inl ⟨⟨N,some f⟩,rfl⟩
    | some q=>exact .inr ⟨⟨N,f,q,h _ rfl⟩,rfl⟩

def Source.job (p:Source):RunJob:=⟨p.base.graph.n,p.prepared,fun q h=>(p.prepared_bound q h).2.1⟩

theorem Source.job_file:Prints Source.raw (fun p=>p.job.raw):=by
  have src:Prints Source.raw Source.raw:=copy Source.raw
  have plan_:Prints Source.raw (fun p=>optionalWord p.base.graph.n p.prepared):=
    NativeValueOracle.Capped.totalize Source.original
  have state:Prints Source.raw (fun p=>stateSource (p.base.graph.n,p.prepared)):=
    src.second.first.first.both plan_
  have flag:=state.then_ (requested_flag.reindex (fun p:Source=>(p.base.graph.n,p.prepared)))
  exact flag.append state

theorem Source.total_le_raw (p:Source):p.base.graph.n≤p.raw.length:=by
  simp only [Source.raw,ReachQuery.raw,NativeDfsLeaf.Product.pair_size,GraphFile.size,
    tally,List.length_replicate]
  omega

theorem Source.job_size (p:Source):p.job.raw.length≤25*(p.raw.length+1)^2:=by
  have bound:(optionalWord p.base.graph.n p.prepared).length≤20*(p.base.graph.n+1)^2+1:=by
    cases h:p.prepared with
    | none=>simp only [optionalWord,Option.isSome_none,Option.elim_none,List.length_cons,List.length_nil];omega
    | some q=>
      have size:=word_size p.base.graph.n q ((p.prepared_bound q h).2.1)
      simpa only [optionalWord,Option.isSome_some,Option.elim_some,List.length_cons] using Nat.add_le_add_right size 1
  have h:=p.total_le_raw
  have sq:=Nat.pow_le_pow_left (Nat.succ_le_succ h) 2
  change (p.job.request.isSome::pair (tally p.base.graph.n) (optionalWord p.base.graph.n p.prepared)).length≤_
  simp only [List.length_cons,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate]
  nlinarith

theorem Source.result_size (p:Source):p.job.result.length≤4*(p.raw.length+1)^2:=by
  exact (reply_size p.base.graph.n _).trans
    (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.succ_le_succ p.total_le_raw) 2))

end Paper7.PermissionBridgeOrdinary.CorePlan
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.RunJob.cover
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.Source.job_file
