import Paper7.RegionDemandLevels
/-! Bare-file D4a for a fixed maximum dependency depth, with the endpoint
height and the sum of the actual regional fees on one displayed prefix. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem Path.length_rank {x:Source} {v e:ℕ} {xs:List ℕ} (p:Path x v e xs):xs.length≤v+1:=by
  induction p with
  | stop=>simp
  | next _ drop _ ih=>simp only [List.length_cons];omega

theorem Within.of_rank (x:Source) (order:∀v<x.rows.length,∀w∈(x.region v).successors,w<v)
    (n v:ℕ) (rank:v≤n) (live:v<x.rows.length):Within x n v:=by
  induction n generalizing v with
  | zero=>
    have zero:v=0:=by omega
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw;have:=order v live w hw;omega
  | succ n ih=>
    intro k edge
    exact ih k.vertex (by have:=edge.2.1;omega) (edge.2.1.trans live)

theorem fixed_path (D:Decider) (d:Fin D.k) (a n:ℕ):∃Z:Decider,∃o:Fin Z.k,∃A b:ℕ,∃C:ℝ,0≤C ∧
    ∀(q:Query) (f:q.x.Values) (M J W:ℕ) (T h:ℕ→ℕ),q.x.Ground f D d M J W T→
    Limits q.x a M J W T h→Within q.x n q.v→let P:=A*(q.x.limit+1)^b
    ∃t:ℕ,∃end_ xs,Path q.x q.v end_ xs ∧ xs.length≤min (n+1) q.x.rows.length ∧
    (t:ℝ)≤(P:ℝ)*(2:ℝ)^((h end_:ℝ)+C*(xs.map (fun w=>(q.x.region w).cost)).sum) ∧
    FileCall.Returns Z o (Fields.word q.file) (Fields.word (f q.v (Source.number q.pins)).file) t P:=by
  obtain ⟨Z,o,A,b,C,hC,run_⟩:=fixed_depth D d a n
  refine ⟨Z,o,A,b,C,hC,?_⟩;intro q f M J W T h gr small inside
  obtain ⟨t,ht,ret⟩:=run_ q f M J W T h gr small inside
  obtain ⟨v,xs,path,len,rate⟩:=realized q.x h C n q.v
  rw [rate] at ht
  exact ⟨t,v,xs,path,le_min len (path.length_rank.trans q.live),ht,ret⟩

end Paper7.RegionHierarchy.Deployment.Demand
#print axioms Paper7.RegionHierarchy.Deployment.Demand.fixed_path
