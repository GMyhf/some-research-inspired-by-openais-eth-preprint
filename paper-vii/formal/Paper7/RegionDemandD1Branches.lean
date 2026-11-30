import Paper7.RegionDemandD1Local
import Paper7.NativeDfsOriginalMeter
/-! The original branch test opens a real mesh, or writes the true bare
leaf request into the shared stack. Its identity return only prepares the
leaf file; the numerical computation follows on its own physical phase. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.D1Frames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open NativeDfsActive NativeDfsActive.History NativeDfsActive.Control NativeDfsActive.Storage
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Frames

inductive Dispatch (C:ℕ):Rooted→Event→Prop
  | leaf (r:Rooted) (ok:ordinaryInput r) (h:keeps (Depth.threshold C) r=false):Dispatch C r (.complete r.leaf.source)
  | mesh (r:Rooted) (ok:ordinaryInput r) (h:keeps (Depth.threshold C) r=true) (z:Parent)
      (same:r.source=z.rooted):Dispatch C r (beginEvent z)

structure Branch (C:ℕ) where
  node:Routine
  A:ℕ
  e:ℕ
  run_:∀{r evt},Dispatch C r evt→let P:=A*(r.source.length+evt.code.length+1)^e
    ∃t≤P,∃w≤P,Transfer node (wrap .node r.source) evt t w

theorem branches (C:ℕ):Nonempty (Branch C):=by
  obtain ⟨R,r,A,a,copied⟩:=(copy (id:Word→Word)).computes
  let copy_:Routine:=⟨R,r⟩
  let L:=Depth.threshold C
  have pos:0<L:=by change 0<(131072*C+4)^2;positivity
  obtain ⟨node,B,b,runs⟩:=node_operation L pos copy_
  have poly:PolyBound (fun d=>B*(d+1)^b+A*(d+1)^a):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨F,f,enough⟩:=poly;refine ⟨⟨node,F,f,?_⟩⟩
  intro v evt mode
  let d:=v.source.length+evt.code.length;let price:=B*(d+1)^b;let P:=F*(d+1)^f
  have cap:price+A*(d+1)^a≤P:=enough d
  have get {t w} (h:NodeOp L copy_ v evt t w) (time_:t≤A*(d+1)^a) (room:w≤A*(d+1)^a):
      ∃u≤P,∃w'≤P,Transfer node (wrap .node v.source) evt u w':=by
    obtain ⟨z,hz,act⟩:=runs h;change z≤price+t at hz
    exact ⟨z,by omega,price+w,by omega,Transfer.nodeCall _ _ _ _ act⟩
  cases mode with
  | leaf input off=>
    obtain ⟨t,ht,raw⟩:=copied v.leaf.source
    let H:=A*(v.leaf.source.length+1)^a
    have bySize:H≤A*(d+1)^a:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by dsimp only [d,Event.code,List.length_cons];omega) a)
    exact get (.ended v input off v.leaf.source t H raw) (ht.trans bySize) bySize
  | mesh input keep z eq=>exact get (.entered v input keep z eq) (Nat.zero_le _) (Nat.zero_le _)

theorem Branch.physical {C:ℕ} (br:Branch C) {ops:Fin n→Routine} (m:Table ops) (i leaf:Fin n)
    (s:Kernel br.node i leaf) (sel:ops i=s.routine):∃A e:ℕ,∀{r evt},Dispatch C r evt→
    ∀{p},Located i (wrap .node r.source) p→∀M W,let P:=A*(r.source.length+evt.code.length+1)^e
    P≤M→P≤W→Suspend.One m.routine M W P p (adapt i leaf (wrap .node r.source) evt):=by
  obtain ⟨B,b,act⟩:=s.one m i leaf sel
  have poly:PolyBound (fun d=>br.A*(d+1)^br.e+B*(d+3)^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,fees⟩:=poly;refine ⟨A,e,?_⟩;intro r evt cmd p loc M W;dsimp only;intro bytes work
  let d:=r.source.length+evt.code.length;let P:=A*(d+1)^e;let H:=br.A*(d+1)^br.e
  let Q:=B*((wrap .node r.source).length+evt.code.length+1)^b
  have cost_:Q≤B*(d+3)^b:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [History.wrapped_node];dsimp only [d];omega) b)
  have pay:H+B*(d+3)^b≤P:=fees d
  have frame:P≤M:=bytes;have room:P≤W:=work
  obtain ⟨t,ht,w,hw,real⟩:=br.run_ cmd
  change t≤H at ht;change w≤H at hw
  exact (act real loc M W (show Q≤M by omega) (show Q+w≤W by omega)).weaken (show Q+t≤P by omega)

end Paper7.RegionHierarchy.Deployment.Demand.D1Frames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.D1Frames.branches
#print axioms Paper7.RegionHierarchy.Deployment.Demand.D1Frames.Branch.physical
