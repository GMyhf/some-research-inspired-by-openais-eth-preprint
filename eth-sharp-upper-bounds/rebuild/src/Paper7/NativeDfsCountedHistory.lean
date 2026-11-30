import Paper7.NativeDfsCallEnvelope
/-! The real controller uses a bounded number of instructions on every
root-to-leaf descent. The induction consumes only local time/space
facts for a transition, never any child answer as an input. -/
noncomputable section
namespace Paper7.NativeDfsActive.History
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines NativeDfsControl.StackFile
open NativeDfsLeaf.RingFiles Control Meter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

abbrev Leaf.lg (a:Leaf):=(a.n.scale/a.n.delta).log2
abbrev Leaf.Capped (a:Leaf) (C c:ℕ):=a.n.p≤Rate.cap C c a.n.scale a.lg a.n.depth
abbrev Level.on (b:Level) (C:ℕ):=keeps (Depth.threshold C) b.before.r=true

theorem Level.high (b:Level) (C:ℕ) (on_:b.on C):Depth.threshold C≤(b.s.scale/b.s.delta).log2:=
  (of_decide_eq_true on_).1

theorem Level.path (b:Level) (C:ℕ) (legal:Legal b.before) (root:RootBounds b.h.g C):
    8^b.s.depth*b.s.E≤C*b.s.scale:=by
  have start:8^b.s.depth*b.s.E≤b.h.g.E:=legal.bounds.path
  apply start.trans
  have sc:b.s.scale=b.h.g.s:=legal.bounds.scale
  rw [sc];exact root.wire

theorem Level.descendCap (b:Level) (C c:ℕ) (legal:Legal b.before) (root:RootBounds b.h.g C)
    (on_:b.on C) (old:b.before.Capped C c) (t:b.z.points) (j:Fin (b.q t).N)
    (a:Pick ((b.q t).visit j)) (g:Fin 64):(b.link t j a g).site.Capped C c:=by
  have path:=b.path C legal root
  have um:=(Depth.original b.s.scale b.s.delta b.s.depth b.s.E C (b.high C on_) b.s.active path).2.2.1
  exact Rate.next ((Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide:0<8))).trans path) old um t

/-- Local step facts at attainable words and the invariant preserved on
an issued group ticket. The return value and cost of the child are
produced by `clocked_tree`'s own induction. -/
structure Transitions (op:Rule) (C:ℕ) (good:Leaf→Prop):Prop where
  leaf (a:Leaf) (ok:good a) (valid:Legal a) (off:keeps (Depth.threshold C) a.r=false):op (wrap .node a.r.source) (.complete a.file)
  enter (b:Level) (ok:good b.before) (valid:Legal b.before) (yes:b.on C):
    op (wrap .node b.before.r.source) (.advance (wrap .mesh (Sweep.mk b.z b.z.order []).source))
  locals (b:Level) (ok:good b.before) (valid:Legal b.before) (yes:b.on C)
      (done_ todo:List b.z.points) (order:b.z.order=done_++todo):FrameSteps op b.mesh b.values todo (done_.flatMap (b.mesh.entries b.values))
  child (b:Level) (ok:good b.before) (valid:Legal b.before) (yes:b.on C) (t:b.z.points) (j:Fin (b.q t).N)
      (a:Pick ((b.q t).visit j)) (g:Fin 64):good (b.link t j a g).site

theorem clocked_tree (C c:ℕ):∃K:ℕ,∀(op:Rule) (good:Leaf→Prop),Transitions op C good→∀(a:Leaf),
    Legal a→RootBounds a.h.g C→a.Capped C c→good a→Run op (wrap .node a.r.source) a.file
      (Rate.clock K a.n.scale a.lg a.n.depth) a.n.graph.E:=by
  obtain ⟨K,paid⟩:=Rate.summable C c
  refine ⟨K,?_⟩;intro op good rules
  have main (E:ℕ):∀a:Leaf,a.n.graph.E=E→Legal a→RootBounds a.h.g C→a.Capped C c→good a→
      Run op (wrap .node a.r.source) a.file (Rate.clock K a.n.scale a.lg a.n.depth) E:=by
    induction E using Nat.strong_induction_on with
    | h E ih=>
      intro a count legal root cap ok
      cases on_:keeps (Depth.threshold C) a.r with
      | false=>exact (Run.done (rules.leaf a ok legal on_)).weaken (Rate.one_clock ..) (Nat.zero_le _)
      | true=>
        obtain ⟨b,before⟩:=legal.active root on_;subst a
        let s:=b.s;let l:=(s.scale/s.delta).log2;let n:=Rate.clock K s.scale l (s.depth+1)
        have children (t:b.z.points) (j:Fin (b.q t).N) (a:Pick ((b.q t).visit j)) (g:Fin 64):
            Run op (wrap .node (groupChild (ticketFor ((b.q t).visit j) (b.q t).pos a) g).source)
              (block s.scale ((b.q t).node.sheet 7) b.z.ell (b.values t j a g)) n (E-1):=by
          let r:=(b.link t j a g).site
          have lt:r.n.graph.E<E:=(b.smaller t j a g).trans_eq count
          exact (ih r.n.graph.E lt r rfl (b.legal_child legal t j a g) root
            (b.descendCap C c legal root on_ cap t j a g) (rules.child b ok legal on_ t j a g)).weaken le_rfl (by omega)
        have play:=Meter.mesh op b.mesh b.values n (E-1) (Rate.probes b.z) (Rate.top b.z)
          (fun _=>le_rfl) (fun t _=>Rate.below_top b.z t) children b.z.order (rules.locals b ok legal on_) [] b.z.order rfl
        change Run op (wrap .mesh (Sweep.mk b.z b.z.order []).source) b.completed.output _ _ at play
        rw [b.answer] at play
        have total:=paid b.z (b.high C on_) (b.path C legal root) cap
        have pos:0<E:=(Nat.zero_le _).trans_lt (b.s.active.trans_eq count)
        exact ((Block.advance (rules.enter b ok legal on_)).finish play).weaken total (by omega)
  exact fun a=>main a.n.graph.E a rfl

end Paper7.NativeDfsActive.History
#print axioms Paper7.NativeDfsActive.History.clocked_tree
