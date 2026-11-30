import Paper7.RegionDemandSplitCharge
/-! Ordinary polynomial preparation as one genuine transition to another
phase, including a tail transfer that retains no suspended caller. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.Frames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Emitter {α:Type} (src:α→Word) (evt:α→Event) where
  routine:Routine
  A:ℕ
  e:ℕ
  run_:∀x,let P:=A*((src x).length+1)^e
    ∃t≤P,routine.takes (false::src x) (evt x).code t P

theorem emit {α:Type} {src:α→Word} {evt:α→Event} (ready:Computes src (fun x=>(evt x).code)):Nonempty (Emitter src evt):=by
  let input:=fun x=>false::src x
  have bare:Computes input (fun x=>(evt x).code):=(dropOne (fun _:α=>false) src).computes.then_ ready
  obtain ⟨R,o,B,b,run_⟩:=bare
  have p:PolyBound (fun n=>B*(n+2)^b):=(PolyBound.constant B).mul ((PolyBound.identity.add (PolyBound.constant 2)).pow b)
  obtain ⟨A,e,covers⟩:=p;refine ⟨⟨⟨R,o⟩,A,e,?_⟩⟩
  intro x;obtain ⟨t,ht,go⟩:=run_ x
  have cap:B*((src x).length+2)^b≤A*((src x).length+1)^e:=covers _
  exact ⟨t,ht.trans cap,space_mono go cap⟩

theorem emitted {α:Type} {src:α→Word} {evt:α→Event} {ops:Fin n→Routine} (m:Table ops) (i:Fin n)
    (s:Emitter src evt) (selected:ops i=s.routine) (a:α) (L M W:ℕ)
    (first:(enter i (src a)).length≤L) (out:(evt a).code.length≤L) (bytes:L≤M) (room:cost m.A m.e s.A s.e L≤W):
    Suspend.One m.routine M W (cost m.A m.e s.A s.e L) (enter i (src a)) (evt a):=by
  obtain ⟨t,ht,used⟩:=s.run_ a
  have leg:(ops i).takes (false::src a) (evt a).code t (s.A*((src a).length+1)^s.e):=selected ▸ used
  obtain ⟨u,hu,go⟩:=entering m i (src a) (evt a) t _ leg
  have sz:(src a).length≤L:=(by simp only [enter,save,List.length_append,List.length_cons];omega : (src a).length≤(enter i (src a)).length) |>.trans first
  have left:=Nat.mul_le_mul_left s.A (Nat.pow_le_pow_left (Nat.add_le_add_right sz 1) s.e)
  have right:=Nat.mul_le_mul_left m.A (Nat.pow_le_pow_left (Nat.add_le_add_right first 1) m.e)
  have allowed:1+m.A*(L+1)^m.e+s.A*(L+1)^s.e≤W:=room
  have actual:=space_mono go (show m.A*((enter i (src a)).length+1)^m.e+s.A*((src a).length+1)^s.e≤W by omega)
  change t≤s.A*((src a).length+1)^s.e at ht;change u≤m.A*((enter i (src a)).length+1)^m.e+t at hu
  exact (Suspend.One.of_return (first.trans bytes) (out.trans bytes) actual).weaken (show 1+u≤1+m.A*(L+1)^m.e+s.A*(L+1)^s.e by omega)

end Paper7.RegionHierarchy.Deployment.Demand.Frames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.Frames.emitted
