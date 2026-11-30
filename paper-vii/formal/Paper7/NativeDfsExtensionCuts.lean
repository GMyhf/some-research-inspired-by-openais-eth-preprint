import Paper7.NativeDfsExtensionRebook
import Paper7.NativeDfsExtensionNode
import Paper7.NativeDfsCountedHistory
/-! Strong induction on the raw graph's edge count generates every recursive
call. The original depth, retained mesh and screened-address limits give the
same geometric clock for every permissible field width. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsActive
open NativeDfsActive.History (Legal RootBounds)
open NativeDfsActive.Meter (Rule Run Block)
open Contour
structure Transitions (op:Rule) (C:ℕ) (good:Stop→Prop):Prop where
  leaf (a:Stop) (ok:good a) (valid:Legal a.geo) (off:Control.keeps (Depth.threshold C) a.geo.r=false):
    op (wrap .node a.frame.file) (.complete a.file)
  enter (b:Layer) (ok:good b.stop) (valid:Legal b.geo.before) (yes:b.geo.on C):
    op (wrap .node b.stop.frame.file) (Physical.beginEvent b.start)
  locals (b:Layer) (ok:good b.stop) (valid:Legal b.geo.before) (yes:b.geo.on C)
      (done_ todo:List b.z.points) (order:b.plan.p.order=done_++todo):
    Contour.FrameSteps op b.plan b.values todo (done_.flatMap (b.plan.entries b.values))
  child (b:Layer) (ok:good b.stop) (valid:Legal b.geo.before) (yes:b.geo.on C) (t:b.z.points) (j:Fin (b.q t).N)
      (a:Control.Pick ((b.q t).visit j)) (g:Fin 64):good (b.next t j a g)

theorem clocked_tree (C c:ℕ):∃K:ℕ,∀(op:Rule) (good:Stop→Prop),Transitions op C good→∀(a:Stop),
    Legal a.geo→History.RootBounds a.geo.h.g C→a.geo.Capped C c→good a→Run op (wrap .node a.frame.file) a.file
      (Rate.clock K a.n.scale a.geo.lg a.n.depth) a.n.graph.E:=by
  obtain ⟨K,paid⟩:=Rate.summable C c
  refine ⟨K,?_⟩;intro op good rules
  have main (E:ℕ):∀a:Stop,a.n.graph.E=E→Legal a.geo→History.RootBounds a.geo.h.g C→a.geo.Capped C c→good a→
      Run op (wrap .node a.frame.file) a.file (Rate.clock K a.n.scale a.geo.lg a.n.depth) E:=by
    induction E using Nat.strong_induction_on with
    | h E ih=>
      intro a count legal root cap ok
      cases on_:Control.keeps (Depth.threshold C) a.geo.r with
      | false=>exact (Run.done (rules.leaf a ok legal on_)).weaken (Rate.one_clock ..) (Nat.zero_le _)
      | true=>
        obtain ⟨geo,old⟩:=legal.active root on_
        cases a with
        | mk oldGeo inp compat pos=>
          change geo.before=oldGeo at old
          subst oldGeo
          let b:Layer:=⟨geo,inp,compat⟩
          let s:=b.s;let l:=(s.scale/s.delta).log2;let n:=Rate.clock K s.scale l (s.depth+1)
          have children (t:b.z.points) (j:Fin (b.q t).N) (a:Control.Pick ((b.q t).visit j)) (g:Fin 64):
              Run op (wrap .node (childSource (((b.plan.q t).visit j).ticket a) g))
                (Leaf.block ((b.plan.q t).visit j).use (b.values t j a g)) n (E-1):=by
            let r:=b.next t j a g
            have lt:r.n.graph.E<E:=(geo.smaller t j a g).trans_eq count
            rw [b.child_file,b.child_value]
            exact (ih r.n.graph.E lt r rfl (geo.legal_child legal t j a g) root
              (geo.descendCap C c legal root on_ cap t j a g) (rules.child b ok legal on_ t j a g)).weaken le_rfl (by omega)
          have play:=Contour.mesh op b.plan b.values n (E-1) (Rate.probes b.z) (Rate.top b.z)
            (fun _=>le_rfl) (fun t _=>Rate.below_top b.z t) children b.plan.p.order (rules.locals b ok legal on_) [] b.plan.p.order rfl
          change Run op (wrap .mesh b.start.initial.source)
              (b.plan.finished (b.plan.p.order.flatMap (b.plan.entries b.values))).problem.output _ _ at play
          rw [b.returned] at play
          have total:=paid b.z (geo.high C on_) (geo.path C legal root) cap
          have nz:0<E:=(Nat.zero_le _).trans_lt (b.s.active.trans_eq count)
          exact ((Block.advance (rules.enter b ok legal on_)).finish play).weaken total (by omega)
  exact fun a=>main a.n.graph.E a rfl
end Paper7.NativeDfsExtension
