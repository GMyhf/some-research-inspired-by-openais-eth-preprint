import Paper7.RegionDemandFrameEmit
import Paper7.NativeDfsCountedHistory
/-! Refinement of the original D1 evaluation into the very same stack
that holds regional continuations. A leaf may take a measured multi-step
run. Internal returns retain the old saved file and the full child answer. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.D1Frames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open NativeDfsActive NativeDfsActive.Meter Frames
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

inductive Located (i:ℕ):Word→Word→Prop
  | entered (x:Word):Located i x (enter i x)
  | returned (p y:Word):Located i (StackFile.resume p y) (back i p y)

def lift (i:ℕ):Event→Event
  | .advance s=>.advance (enter i s)
  | .descend c p=>.descend (enter i c) (Frames.save i p)
  | .complete y=>.complete y

inductive Macro (R:Routine) (i M W K H:ℕ) (x:Word):Event→Prop
  | step (e:Event) (acted:∀p,Located i x p→Suspend.One R M W K p (lift i e)):Macro R i M W K H x e
  | local_ (y:Word) (acted:∀p,Located i x p→Suspend.Run R M W K H p y):Macro R i M W K H x (.complete y)

theorem refined {R:Routine} {i M W K H:ℕ} {x y:Word} (ev:Evaluation (Macro R i M W K H) x y):
    ∀p,Located i x p→Suspend.Run R M W (ev.calls*K) (ev.depth+H) p y:=by
  induction ev with
  | returned h=>
    intro p hp;cases h with
    | step _ act=>exact (Suspend.done (act p hp)).weaken (Nat.le_of_eq (Nat.one_mul K).symm) (Nat.zero_le _)
    | local_ _ act=>simpa only [Evaluation.calls,Evaluation.depth,Nat.one_mul,Nat.zero_add] using act p hp
  | advanced h child ih=>
    intro p hp;cases h with
    | step _ act=>
      have use:=Suspend.advance (act p hp) (ih _ (.entered _))
      exact use.weaken (by change K+child.calls*K≤(child.calls+1)*K;rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]) le_rfl
  | descended h child more il ir=>
    intro p hp;cases h with
    | step _ act=>
      have run_:=Suspend.descend (act p hp) (il _ (.entered _)) (ir _ (.returned _ _))
      apply run_.weaken
      · change K+child.calls*K+more.calls*K≤(child.calls+more.calls+1)*K
        rw [Nat.add_mul,Nat.add_mul,Nat.one_mul];omega
      · change max (child.depth+H+1) (more.depth+H)≤max (child.depth+1) more.depth+H
        omega

theorem counted {R:Routine} {i M W K H t d:ℕ} {x y:Word}
    (h:Meter.Run (Macro R i M W K H) x y t d):
    Suspend.Run R M W (t*K) (d+H) (enter i x) y:=by
  obtain ⟨ev,et,ed⟩:=h
  exact (refined ev _ (.entered _)).weaken (Nat.mul_le_mul_right _ et) (Nat.add_le_add_right ed _)

theorem emitted_size (i:ℕ) (e:Event):(lift i e).code.length≤4*(i+e.code.length+1):=by
  cases e <;>simp only [lift,Event.code,enter,Frames.save,List.length_cons,List.length_append,
    ResidueSegments.unary_length,NativeDfsLeaf.Product.pair_size] <;>omega

theorem located_size {i:ℕ} {x p:Word} (h:Located i x p):p.length≤4*(i+x.length+1):=by
  cases h <;>simp only [enter,back,Frames.save,StackFile.resume,List.length_cons,List.length_append,
    ResidueSegments.unary_length,NativeDfsLeaf.Product.pair_size] <;>omega

end Paper7.RegionHierarchy.Deployment.Demand.D1Frames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.D1Frames.counted
