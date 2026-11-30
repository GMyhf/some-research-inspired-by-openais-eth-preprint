import Paper7.NativeDfsHistoryDescent
/-! The original entry program determines a single node routine. Strong
induction on the physical edge count discharges every issued child,
including all groups at every yielded address and every retained point. -/
noncomputable section
namespace Paper7.NativeDfsActive.History
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Control NativeDfsLeaf

theorem evaluation (D:Decider) (d:Fin D.k) (C:ℕ):∃node:Routine,∀(a:Leaf) (T W:ℕ),
    Legal a→RootBounds a.h.g C→a.h.valid D d T W→
    Nonempty (Evaluation (Allows node) (wrap .node a.r.source) a.file):=by
  obtain ⟨Z,z,A,e,direct⟩:=generated D d
  let leaf:Routine:=⟨Z,z⟩
  let L:=Depth.threshold C
  have pos:0<L:=by change 0<(131072*C+4)^2;positivity
  obtain ⟨node,B,f,exec⟩:=node_operation L pos leaf
  have takes {r:Rooted} {evt t W} (h:NodeOp L leaf r evt t W):
      Allows node (wrap .node r.source) evt:=by
    obtain ⟨u,_,ret⟩:=exec h
    exact ⟨u,_,Transfer.nodeCall _ _ _ _ ret⟩
  refine ⟨node,?_⟩
  have main (n:ℕ):∀(a:Leaf),a.n.graph.E=n→∀(T W:ℕ),Legal a→RootBounds a.h.g C→a.h.valid D d T W→
      Nonempty (Evaluation (Allows node) (wrap .node a.r.source) a.file):=by
    induction n using Nat.strong_induction_on with
    | h n ih=>
      intro a edge T W legal root valid
      cases on:keeps L a.r with
      | false=>
        obtain ⟨u,_,ret⟩:=direct a T W valid
        exact ⟨.returned (takes (.ended a.r (legal.input root) on a.file u _ ret))⟩
      | true=>
        obtain ⟨b,before⟩:=legal.active root on
        subst a
        have children:Mesh.Children node b.mesh b.values:=by
          intro t _q j a g
          let site:=(b.link t j a g).site
          have lt:site.n.graph.E<n:=lt_of_lt_of_eq (b.smaller t j a g) edge
          exact Classical.choice (ih site.n.graph.E lt site rfl T W (b.legal_child legal t j a g) root valid)
        have play:Evaluation (Allows node) (wrap .mesh (Sweep.mk b.z b.z.order []).source) b.completed.output:=by
          simpa only [List.nil_append] using walkMesh node b.mesh b.values children b.z.order []
        rw [b.answer] at play
        exact ⟨.advanced (takes (.entered b.before.r (legal.input root) on b.z rfl)) play⟩
  exact fun a T W=>main a.n.graph.E a rfl T W

def seed (h:Direct.Problem):Leaf:=⟨h,h.g.start,initial h.g,Consistent.root h.g⟩

theorem seed_legal (h:Direct.Problem) (root:RootBounds h.g C):Legal (seed h):=
  ⟨Bounds.root root,rfl,rfl⟩

theorem seed_result (h:Direct.Problem):(seed h).result=h.claim:=by
  unfold Leaf.result Leaf.network
  rw [Direct.map_network]
  unfold Direct.Problem.claim Direct.Problem.l Direct.Problem.r
  apply congrArg NativeNetwork.contraction
  apply congrArg₂ (fromPorts h.g.x h.g.y)
  · funext v bs
    exact Placed.root_reduced _ _ _ _
  · funext v bs
    exact Placed.root_reduced _ _ _ _

theorem seed_file (h:Direct.Problem):(seed h).file=h.out:=
  congrArg (NativeDfsLeaf.RingFiles.block h.g.s h.g.p h.g.ell) (seed_result h)

end Paper7.NativeDfsActive.History
#print axioms Paper7.NativeDfsActive.History.evaluation
#print axioms Paper7.NativeDfsActive.History.seed_file
