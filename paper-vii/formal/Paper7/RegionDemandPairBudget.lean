import Paper7.RegionDemandFrameLocal
/-! A physical split call is bounded locally by the lengths of its
original input and the actual returned word. Both emitted requests
and final records are bounded by the corresponding real printer runs. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.Frames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem pair_budget {α:Type} {src req ans:α→Word} {evt:α→Event} {ops:Fin n→Routine}
    (m:Table ops) (i j:Fin n) (s:CallSite src req ans evt j i) (sel:ops i=s.routine):
    ∃A e:ℕ,∀a M W,let P:=A*((src a).length+(ans a).length+1)^e
    P≤M→P≤W→Suspend.One m.routine M W P (enter i (src a)) (call j i (req a) (src a)) ∧
      Suspend.One m.routine M W P (back i (src a) (ans a)) (evt a):=by
  let size:=fun d=>20*(n+d+3)+s.A*(d+1)^s.e+s.A*(3*d+3)^s.e
  have poly:PolyBound (fun d=>size d+cost m.A m.e s.A s.e (size d)):=by
    dsimp only [size,cost];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,fee⟩:=poly;refine ⟨A,e,?_⟩;intro a M W;dsimp only;intro bytes space_
  let d:=(src a).length+(ans a).length;let L:=size d;let P:=A*(d+1)^e
  have frame:P≤M:=bytes;have room:P≤W:=space_
  have due:L+cost m.A m.e s.A s.e L≤P:=fee d
  obtain ⟨t,ht,r0⟩:=s.start a
  obtain ⟨v,hv,r1⟩:=s.resume_ a
  have req_ :=returned_length r0;have out:=returned_length r1
  have idx:=i.isLt
  have tlim:s.A*((src a).length+1)^s.e≤s.A*(d+1)^s.e:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [d];omega) _)
  have vlim:s.A*((pair (src a) (ans a)).length+1)^s.e≤s.A*(3*d+3)^s.e:=by
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left;rw [NativeDfsLeaf.Product.pair_size];dsimp only [d];omega
  have fit:extent j i (src a) (req a) (ans a) (evt a)≤L:=by
    unfold extent
    simp only [enter,back,Frames.save,StackFile.resume,NativeDfsLeaf.Product.pair_size,List.length_append,List.length_cons,ResidueSegments.unary_length] at req_ out ⊢
    change t≤s.A*((src a).length+1)^s.e at ht;change v≤s.A*((pair (src a) (ans a)).length+1)^s.e at hv
    dsimp only [L,size,d] at *;omega
  have raw:=two_steps m i j s sel a L M W fit (by omega) (by omega)
  exact ⟨raw.1.weaken (show cost m.A m.e s.A s.e L≤P by omega),raw.2.weaken (show cost m.A m.e s.A s.e L≤P by omega)⟩

theorem call_complete {α:Type} {src req ans out:α→Word} {ops:Fin n→Routine} (m:Table ops) (i j:Fin n)
    (s:CallSite src req ans (fun x=>.complete (out x)) j i) (sel:ops i=s.routine):
    ∃A e:ℕ,∀x M W F depth,let P:=A*((src x).length+(ans x).length+1)^e
    P≤M→P≤W→Suspend.Run m.routine M W F depth (enter j (req x)) (ans x)→
    Suspend.Run m.routine M W (2*P+F) (depth+1) (enter i (src x)) (out x):=by
  obtain ⟨A,e,paid⟩:=pair_budget m i j s sel;refine ⟨A,e,?_⟩;intro x M W F depth;dsimp only;intro b w child
  obtain ⟨f,g⟩:=paid x M W b w
  let P:=A*((src x).length+(ans x).length+1)^e
  exact (Suspend.descend f child (Suspend.done g)).weaken (show P+F+P≤2*P+F by omega) (by omega)

end Paper7.RegionHierarchy.Deployment.Demand.Frames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.Frames.call_complete
