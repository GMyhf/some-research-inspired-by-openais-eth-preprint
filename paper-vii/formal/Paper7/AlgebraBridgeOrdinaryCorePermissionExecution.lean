import Paper7.AlgebraBridgeOrdinaryCoreOriginal
import Paper7.AlgebraBridgeOrdinaryCorePermissions

/-! End-to-end ordinary execution on the actual positive-permission
sign bank of the original immutable CNF. The single smaller query is
issued on its own numbered graph, and its actual time and space remain
separate from all polynomial preprocessing and postprocessing. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary.CorePlan
open NativeDfsControl NativeDfsControl.Files
open PermissionBridgeQuery (Query Plan)
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

namespace PermissionJob
theorem total_le_raw (p:PermissionJob):p.input.d+1≤p.raw.length:=by
  have hn:p.input.d+1≤p.input.raw.length:=by
    simp only [PermissionFile.raw,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate]
    omega
  simp only [raw,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate]
  omega

theorem source_size (p:PermissionJob):p.source.raw.length≤20*(p.raw.length+1)^2:=by
  have n:=p.total_le_raw
  have l:p.limit≤p.raw.length:=by
    simp only [raw,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate]
    omega
  have root:=p.input.root.isLt
  have sq:=Nat.pow_le_pow_left (Nat.succ_le_succ n) 2
  simp only [source,Source.raw,PermissionFile.query,ReachQuery.raw,
    NativeDfsLeaf.Product.pair_size,GraphFile.size,PermissionFile.graph,tally,List.length_replicate]
  nlinarith

theorem result_size (p:PermissionJob):p.source.job.result.length≤4*(p.raw.length+1)^2:=by
  exact (reply_size (p.input.d+1) _).trans
    (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.succ_le_succ p.total_le_raw) 2))

theorem ordinary (D:Decider) (d:Fin D.k):∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,
    ∀p:PermissionJob,∀t W,
      (∀q,p.source.job.request=some q→FileCall.Returns D d (Fields.word (CoreQuery.raw q))
        (Fields.word (oracleReply q)) t W)→
      ∃u≤C*(p.raw.length+1)^e+t,
        FileCall.Returns Z o (Fields.word p.raw) (Fields.word p.source.job.result) u (C*(p.raw.length+1)^e+W):=by
  obtain ⟨R,r,B,b,work⟩:=Source.ordinary D d
  have post:Prints (fun p:PermissionJob=>pair p.source.job.result p.raw) (fun p=>p.source.job.result):=(copy _).first
  obtain ⟨Z,o,A,a,run_⟩:=callback (NativeValueOracle.Capped.totalize source_file) post R r
  have id_:PolyBound (fun n:ℕ=>n):=PolyBound.identity
  have c(k:ℕ):PolyBound (fun _:ℕ=>k):=PolyBound.constant k
  have sq:PolyBound (fun n:ℕ=>(n+1)^2):=(id_.add (c 1)).pow 2
  have fee:PolyBound (fun n=>A*(n+4*(n+1)^2+1)^a+B*(20*(n+1)^2+1)^b):=
    ((c A).mul (((id_.add ((c 4).mul sq)).add (c 1)).pow a)).add
      ((c B).mul ((((c 20).mul sq).add (c 1)).pow b))
  obtain ⟨C,e,bound⟩:=fee
  refine ⟨Z,o,C,e,?_⟩
  intro p t W oracle
  obtain ⟨s,hs,mid⟩:=work p.source t W oracle
  obtain ⟨u,hu,done_⟩:=run_ p s (B*(p.source.raw.length+1)^b+W) mid
  have input:=p.source_size
  have output:=p.result_size
  have qfee:B*(p.source.raw.length+1)^b≤B*(20*(p.raw.length+1)^2+1)^b:=
    Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.succ_le_succ input) b)
  have shell:A*(p.raw.length+p.source.job.result.length+1)^a≤A*(p.raw.length+4*(p.raw.length+1)^2+1)^a:=
    Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) a)
  have cap:=bound p.raw.length
  dsimp only at cap
  refine ⟨u,by omega,space_mono done_ (by omega)⟩

theorem accepted_result (p:PermissionJob) (large:2≤p.input.d+1) (q:Plan) (yes:p.source.prepared=some q):
    p.source.job.result=reply (width (p.input.d+1)) (some (CopyCuts.countCNF p.input.root p.input.signs)):=by
  change reply (width (p.input.d+1)) (p.source.prepared.map (fun q=>PermissionBridgeQuery.answer q PermissionBridgeQuery.value))=_
  rw [yes,Option.map_some,(p.counted large q yes).2]

theorem request_bound (p:PermissionJob) (q:Query) (yes:p.source.job.request=some q):q.n≤p.limit:=
  (p.source.request_bound q yes).1

end PermissionJob
end Paper7.PermissionBridgeOrdinary.CorePlan
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.PermissionJob.ordinary
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.PermissionJob.accepted_result
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.PermissionJob.request_bound
