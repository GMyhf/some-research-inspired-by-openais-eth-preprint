import Paper7.RegionDemandGroundMeasured
import Paper7.RegionDemandD2LeafAssembly
/-! The signed D2 request enters the real ground file with its original
ordered local vertex and external region coordinates. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.GroundFrames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Frames
open Suspend (One Run)

structure GroundCode (ops:Fin n→Routine) (region local_ act:Fin n) (D:Decider) (d:Fin D.k) where
  entry:Emitter Site.source (siteEvent act)
  entryOut:ops local_=entry.routine
  ground:Driver D d region act
  groundOut:ops act=ground.routine

theorem GroundCode.site {ops:Fin n→Routine} {region local_ act:Fin n} {D:Decider} {d:Fin D.k}
    (g:GroundCode ops region local_ act D d) (m:Table ops):
    ∃A e:ℕ,∀(s:Site) (a:Dialogue s.row.U) (value:Key s.row.U→Word) (M J T W B S F level:ℕ),
    a.source=s.argument→a.count≤J→a.Extent M→a.Runs D d T W→a.Uses value→
    let P:=A*(s.row.state.length+M+J+W+1)^e
    P≤B→P≤S→(∀j (_hj:j+1<a.count),Run m.routine B S F level
      (enter region (queryFile s.row.origin (a.op j).key)) (value (a.op j).key))→
    Run m.routine B S (P*(1+T+F)) (level+1) (enter local_ s.source) a.reply:=by
  obtain ⟨K,k,front⟩:=local_bound m local_ g.entry g.entryOut
  obtain ⟨G,h,sz⟩:=Site.size_bound
  let L:=fun x=>50*(n+x+1)
  let clock:=fun x=>cost m.A m.e g.ground.A g.ground.e (L x)
  let start:=fun x=>K*(G*(x+1)^h+1)^k
  have poly:PolyBound (fun x=>start x+x*(2*clock x+1)+x+L x+clock x):=by
    dsimp only [start,L,clock,cost];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly;refine ⟨A,e,?_⟩;intro s a value M J T W B S F level initial count area runs uses
  dsimp only;intro frame work children
  let N:=s.row.state.length+M+J+W;let P:=A*(N+1)^e;let b:=K*(s.source.length+1)^k
  let l:=50*(n+s.row.origin.length+M+1);let c:=cost m.A m.e g.ground.A g.ground.e l
  have bound:start N+N*(2*clock N+1)+N+L N+clock N≤P:=pay N
  have head:s.row.origin.length≤s.row.state.length:=by unfold Row.state;rw [NativeDfsLeaf.Product.pair_size,NativeDfsLeaf.Product.pair_size];omega
  have raw:s.row.state.length≤N:=by dsimp only [N];omega
  have small:l≤L N:=by dsimp only [L,l,N];omega
  have fee:c≤clock N:=D2Frames.cost_mono _ _ _ _ small
  have j:J≤N:=by dsimp only [N];omega
  have w:W≤N:=by dsimp only [N];omega
  have size:s.source.length≤G*(N+1)^h:=(sz s).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right raw 1) h))
  have price:b≤start N:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right size 1) _)
  have bytes:P≤B:=frame;have room:P≤S:=work
  have one:=front s B S (show b≤B by omega) (show b≤S by omega)
  have next:=g.ground.measured m region act g.groundOut s.row.origin a value M J T W B S F level count area runs uses
    (show l≤B by omega) (show c+W≤S by omega) children
  rw [initial] at next
  have total:=Suspend.advance one next
  have local_:J*(2*c)≤N*(2*clock N+1):=Nat.mul_le_mul j (by omega)
  have cap:b+J*(2*c)≤P:=by omega
  have jt:=Nat.mul_le_mul_right T (show J≤P by omega)
  have jf:=Nat.mul_le_mul_right F (show J≤P by omega)
  apply total.weaken _ le_rfl
  change b+J*((c+T)+c+F)≤P*(1+T+F)
  rw [show J*((c+T)+c+F)=J*(2*c)+J*T+J*F by ring,Nat.mul_add P,Nat.mul_add P,Nat.mul_one];omega

end Paper7.RegionHierarchy.Deployment.Demand.GroundFrames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.GroundFrames.GroundCode.site
