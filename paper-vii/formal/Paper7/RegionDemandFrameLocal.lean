import Paper7.RegionDemandFrameEmit
/-! A single local polynomial on the incoming physical file bounds
both the tagged transition and its workspace, including its output. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.Frames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem local_bound {α:Type} {src:α→Word} {evt:α→Event} {ops:Fin n→Routine} (m:Table ops) (i:Fin n)
    (s:Emitter src evt) (out:ops i=s.routine):∃A e:ℕ,∀x M W,let P:=A*((src x).length+1)^e
      P≤M→P≤W→Suspend.One m.routine M W P (enter i (src x)) (evt x):=by
  let length_:=fun x=>i.val+x+3+s.A*(x+1)^s.e
  have poly:PolyBound (fun x=>length_ x+cost m.A m.e s.A s.e (length_ x)):=by
    dsimp only [length_,cost]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,fee⟩:=poly;refine ⟨A,e,?_⟩;intro x M W;dsimp only;intro bytes room
  let d:=(src x).length;let L:=length_ d;let P:=A*(d+1)^e
  have paid:L+cost m.A m.e s.A s.e L≤P:=fee d
  have first:(enter i (src x)).length≤L:=by
    simp only [enter,Frames.save,List.length_cons,List.length_append,ResidueSegments.unary_length];dsimp only [L,d,length_];omega
  obtain ⟨t,ht,ret⟩:=s.run_ x
  have size:(evt x).code.length≤(false::src x).length+t:=returned_length ret
  have last:(evt x).code.length≤L:=by
    rw [List.length_cons] at size;dsimp only [L,d,length_];omega
  change P≤M at bytes;change P≤W at room
  exact (emitted m i s out x L M W first last (by omega) (by omega)).weaken (show cost m.A m.e s.A s.e L≤P by omega)

end Paper7.RegionHierarchy.Deployment.Demand.Frames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.Frames.local_bound
