import Paper7.RegionDemandRegionalStack
import Paper7.RegionDemandScalarDynamic
/-! A single ordinary evaluator, fixed before the region graph, widths
and depth are given. All live D1/D2 and ground continuations reside on
the same flat file, with polynomial total space through arbitrary depth. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.Dynamic
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Frames
open Suspend (Run)

theorem stage (D:Decider) (d:Fin D.k):∃R:Routine,∃phase A e K:ℕ,Stage R phase D d A e K:=by
  let region:=BatchFrames.client (0:Fin 3);let site:=BatchFrames.client (1:Fin 3);let act:=BatchFrames.client (2:Fin 3)
  let d2:=BatchFrames.slot 3 0
  obtain ⟨entry⟩:=root_site d2;obtain ⟨original⟩:=GroundFrames.site_request act;obtain ⟨dr⟩:=GroundFrames.driver D d region act
  let tail:Fin 3→Routine:=![entry.routine,original.routine,dr.routine]
  obtain ⟨ops,selected,⟨body⟩⟩:=BatchFrames.install tail (1:Fin 3)
  let g:GroundFrames.GroundCode ops region site act D d:=⟨original,selected 1,dr,selected 2⟩
  obtain ⟨m⟩:=Frames.assembled dr.routine ops
  obtain ⟨A,e,K,go⟩:=regional m region d2 site act entry (selected 0) body g
  exact ⟨m.routine,region,A,e,K,go⟩

def charge (x:Source) (P K:ℕ) (T:ℕ→ℕ):ℕ→ℕ→ℕ
  | 0,_=>0
  | n+1,v=>2^toll K (x.region v)*(P*(1+T v+RegionHierarchy.largest (charge x P K T n) (predecessors x v)))

theorem traverse {D:Decider} {d:Fin D.k} {R:Routine} {phase A e K:ℕ} (machine:Stage R phase D d A e K)
    (x:Source) (f:x.Values) (M J W:ℕ) (T:ℕ→ℕ) (gr:x.Ground f D d M J W T)
    (n:ℕ) (q:Demand.Query) (same:q.x=x) (rank:q.v<n):
    let P:=A*(x.limit+M+J+W+1)^e
    Run R P P (charge x P K T n q.v) (n*(x.limit+9)) (enter phase q.file) (f q.v (Source.number q.pins)).file:=by
  induction n generalizing q with
  | zero=>omega
  | succ n ih=>
    subst x;let P:=A*(q.x.limit+M+J+W+1)^e
    let F:=RegionHierarchy.largest (charge q.x P K T n) (predecessors q.x q.v)
    have children (k:Key q.x.limit) (edge:q.x.legal q.v k):Run R P P F (n*(q.x.limit+9))
        (enter phase (q.child k edge).file) (q.x.expected f k):=by
      have down:k.vertex<n:=by have:=edge.2.1;omega
      have play:=ih (q.child k edge) rfl down
      have mem:k.vertex∈predecessors q.x q.v:=List.mem_filter.mpr ⟨edge.1,decide_eq_true edge.2.1⟩
      exact play.weaken (RegionHierarchy.largest_dominates _ mem) le_rfl
    have played:=machine q f M J W T gr F (n*(q.x.limit+9)) children
    exact played.weaken le_rfl (by rw [Nat.succ_mul];omega)

theorem ordinary (D:Decider) (d:Fin D.k):∃Z:Routine,∃B b A e K:ℕ,
    ∀(q:Demand.Query) (f:q.x.Values) (M J W:ℕ) (T:ℕ→ℕ),q.x.Ground f D d M J W T→
    let n:=q.x.limit+M+J+W;let P:=B*(n+1)^b;let H:=A*(n+1)^e
    ∃t≤H*(charge q.x P K T (q.v+1) q.v+1),Z.takes q.file (f q.v (Source.number q.pins)).file t H:=by
  obtain ⟨R,phase,B,b,K,tree⟩:=stage D d
  obtain ⟨S,C,c,run_⟩:=StackMeter.run R
  have framed:Prints (id:Word→Word) (enter phase):=enter_file phase (copy (id:Word→Word))
  obtain ⟨Z,o,G,g,pre⟩:=forward framed S.device S.out
  let base:=fun n:ℕ=>B*(n+1)^b
  let length_:=fun n:ℕ=>(n*(n+9)+1)*(2*base n+2)
  let shell:=fun n:ℕ=>C*(length_ n+1)^c;let prefix_:=fun n:ℕ=>G*(8*(n+1)+1)^g
  have poly:PolyBound (fun n=>prefix_ n+1+shell n+16*base n):=by
    dsimp only [prefix_,shell,length_,base];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly;refine ⟨⟨Z,o⟩,B,b,A,e,K,?_⟩
  intro q f M J W T gr
  let n:=q.x.limit+M+J+W;let P:=base n;let H:=A*(n+1)^e;let v:=q.v+1;let fee:=charge q.x P K T v q.v
  obtain ⟨ev,billed,height⟩:=traverse tree q.x f M J W T gr v q rfl (Nat.lt_succ_self _)
  obtain ⟨t,ht,ret⟩:=run_ P P (v*(q.x.limit+9)) ev (Scalar.final_length ev) height
  let resident:=(v*(q.x.limit+9)+1)*(2*P+2);let fee₀:=C*(resident+1)^c
  have clock:t≤fee₀*(fee+1):=ht.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right billed 1))
  obtain ⟨z,hz,final⟩:=pre q.file _ t (fee₀+16*P) ret
  have U:q.x.limit≤n:=by dsimp only [n];omega
  have v₀:v≤n:=q.live.trans_le (q.x.all_count.trans U)
  have limit:resident≤length_ n:=Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul v₀ (Nat.add_le_add_right U 9)) 1)
  have cost:fee₀≤shell n:=Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right limit 1) c)
  have qlen:q.file.length≤8*(n+1):=q.size.trans (Nat.mul_le_mul_left 8 (Nat.add_le_add_right U 1))
  let init:=G*(q.file.length+1)^g
  have before:init≤prefix_ n:=Nat.mul_le_mul_left G (Nat.pow_le_pow_left (Nat.add_le_add_right qlen 1) g)
  have cap:prefix_ n+1+shell n+16*P≤H:=pay n
  have all_:init+1+fee₀≤H:=by omega
  have small:init+1≤(init+1)*(fee+1):=Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have bill:=Nat.mul_le_mul_right (fee+1) all_;rw [Nat.add_mul] at bill
  change z≤ init+1+t at hz
  exact ⟨z,show z≤H*(fee+1) by omega,space_mono final (show max init (fee₀+16*P)≤H by omega)⟩

end Paper7.RegionHierarchy.Deployment.Demand.Dynamic
#print axioms Paper7.RegionHierarchy.Deployment.Demand.Dynamic.stage
#print axioms Paper7.RegionHierarchy.Deployment.Demand.Dynamic.ordinary
