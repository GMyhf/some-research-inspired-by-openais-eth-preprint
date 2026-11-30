import Paper7.NativeDfsCountedHistory
/-! Specialize the measured tree to the original local machine and its
actual node and frame transitions. This bounds the number of postorder
stack exchanges with no hypotheses about generated children. -/
noncomputable section
namespace Paper7.NativeDfsActive.History
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines NativeDfsControl.StackFile
open Control Meter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem legal_group (node:Routine) (z:Ticket) tail vs:GroupSteps (Allows node) z tail vs:=by
  intro g;exact ⟨group_at node _,return_at node _⟩

theorem legal_frame (node:Routine) (b:Level) (done_ todo:List b.z.points):
    FrameSteps (Allows node) b.mesh b.values todo (done_.flatMap (b.mesh.entries b.values)):=by
  refine ⟨mesh_at node _,?_,fun _ _ _=>point_reply node _,fun _=>mesh_end node _⟩
  intro t rest _;refine ⟨fun _ _=>probe_at node _,?_,fun _=>probe_reply node _⟩
  intro j;exact ⟨fun _ _=>cursor_at node _,fun _ _ _=>legal_group node _ _ _,fun _ _ _=>address_at node _⟩

theorem original_calls (D:Decider) (d:Fin D.k) (C c:ℕ):∃node:Routine,∃K:ℕ,∀(h:Direct.Problem) (T W:ℕ),
    RootBounds h.g C→h.g.p≤c*(h.g.s+1)→h.valid D d T W→
    Run (Allows node) (wrap .node h.g.start.source) h.out (Rate.clock K h.g.s (h.g.s/h.g.delta).log2 0) h.g.E:=by
  obtain ⟨Z,z,_,_,direct⟩:=generated D d
  let leaf:Routine:=⟨Z,z⟩;let L:=Depth.threshold C
  have pos:0<L:=by change 0<(131072*C+4)^2;positivity
  obtain ⟨node,_,_,exec⟩:=node_operation L pos leaf
  obtain ⟨K,clocked⟩:=clocked_tree C c
  have turn {r:Rooted} {evt t w} (h:NodeOp L leaf r evt t w):Allows node (wrap .node r.source) evt:=by
    obtain ⟨v,_,ran⟩:=exec h;exact ⟨v,_,Transfer.nodeCall _ _ _ _ ran⟩
  refine ⟨node,K,?_⟩;intro h T W root cap valid
  let good:=fun a:Leaf=>a.h=h
  have rules:Transitions (Allows node) C good:=by
    constructor
    · intro a same legal off
      obtain ⟨u,_,run_⟩:=direct a T W (same ▸ valid)
      exact turn (.ended a.r (legal.input (same ▸ root)) off a.file u _ run_)
    · intro b same legal yes
      exact turn (.entered b.before.r (legal.input (same ▸ root)) yes b.z rfl)
    · intro b _ _ _ done_ todo _;exact legal_frame node b done_ todo
    · intro b same _ _ _ _ _ _;exact same
  have ran:=clocked _ _ rules (seed h) (seed_legal h root) root (Rate.initial _ _ _ _ _ cap) rfl
  rw [seed_file] at ran;exact ran

end Paper7.NativeDfsActive.History
#print axioms Paper7.NativeDfsActive.History.original_calls
