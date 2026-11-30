import Paper7.RegionDemandScalarStage
import Paper7.RegionHierarchyPaths
/-! A fixed ordinary evaluator for an arbitrarily deep, explicitly supplied
hierarchy of isolated tensors. The height used in the induction is not part
of its input, control, clocks, or saved frames. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.Scalar
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines NativeDfsControl.StackFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Suspend

def charge (x:Source) (P:ℕ) (T:ℕ→ℕ):ℕ→ℕ→ℕ
  | 0,_=>0
  | n+1,v=>P*(1+T v+RegionHierarchy.largest (charge x P T n) (predecessors x v))

theorem traverse {D:Decider} {d:Fin D.k} {R:Routine} {A e:ℕ} (step_:Stage R D d A e)
    (x:Source) (f:x.Values) (M J W:ℕ) (T:ℕ→ℕ) (gr:x.Ground f D d M J W T)
    (sh:∀v<x.rows.length,Shape (x.region v)) (n:ℕ) (q:Demand.Query) (same:q.x=x) (rank:q.v<n):
    let P:=A*(x.limit+M+J+W+1)^e
    Run R P P (charge x P T n q.v) (2*n) (Suspend.fresh q.file) (f q.v (Source.number q.pins)).file:=by
  induction n generalizing q with
  | zero=>omega
  | succ n ih=>
    subst x;let P:=A*(q.x.limit+M+J+W+1)^e;let s:Scalar.Task:=⟨q,sh q.v q.live⟩
    let F:=RegionHierarchy.largest (charge q.x P T n) (predecessors q.x q.v)
    have children (k:Key q.x.limit) (edge:q.x.legal q.v k):Run R P P F (2*n)
        (Suspend.fresh (q.child k edge).file) (q.x.expected f k):=by
      have down:k.vertex<n:=by have:=edge.2.1;omega
      have run_:=ih (q.child k edge) rfl down
      have mem:k.vertex∈predecessors q.x q.v:=List.mem_filter.mpr ⟨edge.1,decide_eq_true edge.2.1⟩
      exact run_.weaken (RegionHierarchy.largest_dominates _ mem) le_rfl
    have exec:=step_ s f M J W T gr F (2*n) children
    exact exec.weaken le_rfl (by omega)

theorem final_length {R:Routine} {M W:ℕ} {q y:Word} (ev:Evaluation (StackMeter.Legal R M W) q y):y.length≤M:=by
  induction ev with
  | returned h=>have cap:=h.2.1;change _+1≤M at cap;omega
  | advanced _ _ ih=>exact ih
  | descended _ _ _ _ ir=>exact ir

theorem dynamic (D:Decider) (d:Fin D.k):∃Z:Routine,∃B b A e:ℕ,
    ∀(q:Demand.Query) (f:q.x.Values) (M J W:ℕ) (T:ℕ→ℕ),q.x.Ground f D d M J W T→
    (∀v<q.x.rows.length,Shape (q.x.region v))→let n:=q.x.limit+M+J+W;let P:=B*(n+1)^b;let H:=A*(n+1)^e
    ∃t≤H*(charge q.x P T (q.v+1) q.v+1),Z.takes q.file (f q.v (Source.number q.pins)).file t H:=by
  obtain ⟨R,B,b,stage_⟩:=stage D d
  obtain ⟨S,K,k,run_⟩:=StackMeter.run R
  have flag:Prints (id:Word→Word) Suspend.fresh:=((copy (id:Word→Word)).tag false).tag false
  obtain ⟨Z,o,G,g,pre⟩:=forward flag S.device S.out
  let base:=fun n:ℕ=>B*(n+1)^b
  let span_:=fun n:ℕ=>(2*n+1)*(2*base n+2)
  let shell:=fun n:ℕ=>K*(span_ n+1)^k
  let start:=fun n:ℕ=>G*(8*(n+1)+1)^g
  have poly:PolyBound (fun n=>start n+1+shell n+16*base n):=by
    dsimp only [start,shell,span_,base]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly;refine ⟨⟨Z,o⟩,B,b,A,e,?_⟩
  intro q f M J W T gr sh
  let n:=q.x.limit+M+J+W;let P:=base n;let H:=A*(n+1)^e;let v:=q.v+1;let fee:=charge q.x P T v q.v
  obtain ⟨ev,billed,depth⟩:=traverse stage_ q.x f M J W T gr sh v q rfl (Nat.lt_succ_self _)
  obtain ⟨t,ht,actual⟩:=run_ P P (2*v) ev (final_length ev) depth
  let resident:=(2*v+1)*(2*P+2);let ctl:=K*(resident+1)^k
  have clock:t≤ctl*(fee+1):=ht.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right billed 1))
  obtain ⟨u,hu,final⟩:=pre q.file _ t (ctl+16*P) actual
  have U:q.x.limit≤n:=by dsimp only [n];omega
  have limit:v≤n:=q.live.trans_le (q.x.all_count.trans U)
  have size:resident≤span_ n:=Nat.mul_le_mul_right _ (show 2*v+1≤2*n+1 by omega)
  have c:ctl≤shell n:=Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.add_le_add_right size 1) k)
  have qlen:q.file.length≤8*(n+1):=q.size.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right U 1))
  have initial:=Nat.mul_le_mul_left G (Nat.pow_le_pow_left (Nat.add_le_add_right qlen 1) g)
  have cap:start n+1+shell n+16*P≤H:=pay n
  let before:=G*(q.file.length+1)^g
  have cost:before+1+ctl≤H:=by change before≤start n at initial;omega
  have x:before+1≤(before+1)*(fee+1):=Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have total:=Nat.mul_le_mul_right (fee+1) cost;rw [Nat.add_mul] at total
  change u≤before+1+t at hu
  refine ⟨u,show u≤H*(fee+1) by omega,space_mono final ?_⟩
  change max before (ctl+16*P)≤H;omega

end Paper7.RegionHierarchy.Deployment.Demand.Scalar
#print axioms Paper7.RegionHierarchy.Deployment.Demand.Scalar.dynamic
