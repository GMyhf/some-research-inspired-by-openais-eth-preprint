import Paper7.RegionDemandD1Kernel
import Paper7.NativeDfsLocalWorkspace
/-! All nine active mesh operations have individual genuine transitions on
the common physical stack, including the return from the 64 group calls. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.D1Frames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open NativeDfsActive NativeDfsActive.Control NativeDfsActive.Storage NativeDfsActive.Meter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Frames

theorem adapt_form (i l:ℕ) (j:Fin 9) (x:(form j).Arg):
    adapt i l ((form j).src x) ((form j).out x)=lift i ((form j).out x):=by
  fin_cases j <;>rfl

theorem Kernel.forms {node:Routine} {ops:Fin n→Routine} (m:Table ops) (i leaf:Fin n) (s:Kernel node i leaf)
    (sel:ops i=s.routine):∃A e:ℕ,∀(j:Fin 9) (x:(form j).Arg) (M W K H:ℕ),let P:=A*((form j).base x+1)^e
    P≤M→P≤W→P≤K→Macro m.routine i M W K H ((form j).src x) ((form j).out x):=by
  obtain ⟨B,b,shape⟩:=Storage.messages node
  obtain ⟨F,f,paid⟩:=s.one m i leaf sel
  have poly:PolyBound (fun u=>F*(2*(B*(u+1)^b)+1)^f):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,bound⟩:=poly;refine ⟨A,e,?_⟩;intro j x M W K H;dsimp only;intro bytes room time_
  let N:=(form j).base x;let Y:=B*(N+1)^b;let P:=A*(N+1)^e
  have sizes:=shape j x Y 0 0 le_rfl
  have first:((form j).src x).length≤Y:=sizes.source;have last:((form j).out x).code.length≤Y:=sizes.emitted
  have cost:F*(((form j).src x).length+((form j).out x).code.length+1)^f≤P:=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show _≤2*Y+1 by omega) f)).trans (bound N)
  apply Macro.step;intro p loc
  have go:=paid ((form j).step node x) loc M W (cost.trans bytes) (by rw [Nat.add_zero];exact cost.trans room)
  rw [adapt_form,Nat.add_zero] at go
  exact go.weaken (cost.trans time_)

set_option maxHeartbeats 1800000
attribute [local irreducible] Parent.rooted Parent.file NodePoint.bank PermissionModulusLift.lifted NativeDfsOrigin.Table.recordFile
attribute [local irreducible] NativeDfsLeaf.RingFiles.block NativeDfsLagrange.Original.samples prefixValue probeValue

theorem Kernel.locals {node:Routine} {ops:Fin n→Routine} (m:Table ops) (i leaf:Fin n) (s:Kernel node i leaf)
    (sel:ops i=s.routine):∃A e:ℕ,∀(z:Mesh) (vs:z.Values) (done_ todo:List z.p.points),z.p.order=done_++todo→
    ∀M W K H:ℕ,let P:=A*(z.p.rooted.length+1)^e
    P≤M→P≤W→P≤K→FrameSteps (Macro m.routine i M W K H) z vs todo (done_.flatMap (z.entries vs)):=by
  obtain ⟨A,e,forms⟩:=s.forms m i leaf sel
  refine ⟨A,e,?_⟩;intro z vs done_ todo order M W K H;dsimp only;intro raw sp cl
  have paid (j:Fin 9) (x:(form j).Arg) (sz:(form j).base x=z.p.rooted.length):
      Macro m.routine i M W K H ((form j).src x) ((form j).out x):=by
    apply forms;all_goals rw [sz];assumption
  have sizes:=congrArg List.length order
  rw [List.length_append] at sizes
  let r:Part:=⟨z,vs,done_,todo,by omega,by omega⟩
  refine ⟨paid 0 r rfl,?_,?_,fun _=>paid 1 r rfl⟩
  · intro t rest split;have len:=congrArg List.length split;rw [List.length_cons] at len
    let tail:Part:=⟨z,vs,done_,rest,by omega,by omega⟩;let m:Mark:=⟨tail,t⟩
    refine ⟨fun i hi=>paid 3 (ProbeAt.mk m i hi) rfl,?_,fun j=>paid 4 (CursorAt.mk m j 0) rfl⟩
    intro j;refine ⟨fun i _=>paid 5 (CursorAt.mk m j i) rfl,?_,?_⟩
    · intro i _ hit
      let c:=CursorAt.mk m j i;let a:=NativeDfsBudget.Masked.Runtime.Cursor.select_ c.v.point.bank i hit
      change GroupSteps _ (ticketFor c.v m.q.pos a) c.frame.pending (c.vs a)
      intro g;let p:=GroupAt.mk c a g
      exact ⟨paid 6 p rfl,paid 7 p rfl⟩
    · intro i _ hit;let c:=CursorAt.mk m j i
      exact paid 8 (GroupAt.mk c (NativeDfsBudget.Masked.Runtime.Cursor.select_ c.v.point.bank i hit) 0) rfl
  · intro t rest split;have len:=congrArg List.length split;rw [List.length_cons] at len
    let tail:Part:=⟨z,vs,done_,rest,by omega,by omega⟩
    exact paid 2 (Mark.mk tail t) rfl

end Paper7.RegionHierarchy.Deployment.Demand.D1Frames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.D1Frames.Kernel.locals
