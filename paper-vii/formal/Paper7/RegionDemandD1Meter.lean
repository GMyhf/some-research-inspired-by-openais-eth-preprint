import Paper7.RegionDemandD1Branches
import Paper7.RegionDemandD1Generated
/-! All reachable D1 phases, including recursive mesh groups and
generated leaves, execute on a single shared outer stack. Each external
tensor answer is consumed at the original precision. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.D1Frames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open NativeDfsActive NativeDfsActive.History NativeDfsActive.Control NativeDfsActive.Storage NativeDfsActive.Meter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Frames

structure Core (ops:Fin n→Routine) (node leaf ext:Fin n) (C:ℕ) where
  selection:Branch C
  kernel_:Kernel selection.node node leaf
  nodeOut:ops node=kernel_.routine
  leaves:Leaves ops leaf ext

theorem Core.metered {ops:Fin n→Routine} {i leaf ext:Fin n} {C:ℕ} (u:Core ops i leaf ext C) (m:Table ops) (c:ℕ):
    ∃K A e:ℕ,∀(h:Direct.Problem) (M W F height:ℕ),RootBounds h.g C→h.g.p≤c*(h.g.s+1)→
    let P:=A*(h.source.length+1)^e
    P≤M→P≤W→Entries m.routine ext M W F height h→Suspend.Run m.routine M W
      (Rate.clock K h.g.s (h.g.s/h.g.delta).log2 0*Rate.localTime P F (Rate.localFactor C c) h.g.s h.g.delta)
      (h.g.E+(height+3)) (enter i (wrap .node h.g.start.source)) h.out:=by
  obtain ⟨J,j,direct⟩:=u.leaves.generated m
  obtain ⟨B,b,node⟩:=u.selection.physical m i leaf u.kernel_ u.nodeOut
  obtain ⟨S,s,stamp⟩:=Storage.birth
  obtain ⟨U,k,data⟩:=source_limit C c S s
  obtain ⟨H,t,begin_⟩:=Sweep.begin_.size_bound
  obtain ⟨G,g,inside⟩:=u.kernel_.locals m i leaf u.nodeOut
  let q:Primitive:=⟨U,k,H,t,G,g,J,j,B,b⟩
  obtain ⟨A,e,total⟩:=q.polynomial
  obtain ⟨K,clocked⟩:=clocked_tree C c
  refine ⟨K,A,e,?_⟩;intro h M W F height root precision;dsimp only;intro frame work valid
  let N:=R h.g;let P:=A*(N+1)^e;let X:=Rate.localTime P F (Rate.localFactor C c) h.g.s h.g.delta
  let op:=Macro m.routine i M W X (height+3)
  let good:=fun a:History.Leaf=>a.h=h ∧ Logged C c S s a
  have used:q.total N≤P:=total N
  obtain ⟨_,_,shapes,extSpace,extTime⟩:=q.covers used
  have bytes:P≤M:=frame;have space_:P≤W:=work
  have pt:P≤X:=Rate.add_clock (node:=P) (rest:=0) (t:=0) (by omega) (by omega) (by simp)
  have archived (a:History.Leaf) (ok:good a) (legal:Legal a):
      a.r.source.length+a.r.leaf.source.length+a.file.length≤q.bytes N:=by
    have seen:=data a legal ok.2;rw [ok.1] at seen;exact seen
  have go {a:History.Leaf} {evt:Event} (ok:good a) (legal:Legal a) (code:evt.code.length≤q.event N)
      (act:Dispatch C a.r evt) {p} (loc:Located i (wrap .node a.r.source) p):
      Suspend.One m.routine M W (q.dispatch N) p (adapt i leaf (wrap .node a.r.source) evt):=by
    let fee:=B*(a.r.source.length+evt.code.length+1)^b
    have len:=archived a ok legal;have under:a.r.source.length≤q.bytes N:=by omega
    have cost:fee≤q.dispatch N:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add under code) 1) b)
    exact (node act loc M W (cost.trans (by omega)) (cost.trans (by omega))).weaken cost
  have rules:Transitions op C good:=by
    constructor
    · intro a ok legal off
      have len:=archived a ok legal
      let D:=J*(a.r.leaf.source.length+1)^j
      have cp:D≤q.direct N:=Nat.mul_le_mul_left J (Nat.pow_le_pow_left (by omega:a.r.leaf.source.length+1≤q.bytes N+1) j)
      have vert:=original_sites a legal;rw [ok.1] at vert
      have overhead:6*(D+784*(a.n.graph.V+a.n.graph.H+1))≤q.repetitions N:=
        Nat.mul_le_mul_left 6 (Nat.add_le_add cp (Nat.mul_le_mul_left 784 (Nat.add_le_add_right vert 1)))
      have estimate:=Rate.leaf_fee a legal (ok.1 ▸ root) ok.2 off D F
      rw [ok.1] at estimate
      let T:=(2^a.n.graph.E+1)*((a.traffic+1)*D+784*(a.n.graph.V+a.n.graph.H+1)*F)
      have rate:(T:ℝ)≤(q.repetitions N:ℝ)*(F+1:ℕ)*Rate.gain (Rate.localFactor C c) h.g.s h.g.delta:=
        estimate.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr overhead) (Nat.cast_nonneg _)) (zero_le_one.trans (Rate.gain_one ..)))
      have code:(Event.complete a.r.leaf.source).code.length≤q.event N:=by
        change a.r.leaf.source.length+1≤_;dsimp only [Primitive.event];omega
      have eval:=direct a M W F height (cp.trans (by omega)) (cp.trans (by omega)) (ok.1 ▸ valid)
      apply Macro.local_;intro p loc
      have prepare:=go ok legal code (.leaf a.r (legal.input (ok.1 ▸ root)) off) loc
      have whole:=Suspend.advance prepare eval
      exact whole.weaken (Rate.add_clock extTime (show q.dispatch N+T≤q.dispatch N+T from le_rfl) rate) le_rfl
    · intro z ok legal on_
      have lens:=archived z.before ok legal
      have src:z.z.rooted.length≤q.bytes N:=by change z.before.r.source.length≤_;omega
      have code:(beginEvent z.z).code.length≤q.event N:=by
        have sz:(beginEvent z.z).code.length≤H*(q.bytes N+1)^t:=(begin_ z.z).trans (Nat.mul_le_mul_left H (Nat.pow_le_pow_left (Nat.add_le_add_right src 1) t))
        dsimp only [Primitive.event];change _≤q.bytes N+4+H*(q.bytes N+1)^t;omega
      apply Macro.step;intro p loc
      exact (go ok legal code (.mesh z.before.r (legal.input (ok.1 ▸ root)) on_ z.z rfl) loc).weaken (by omega)
    · intro z ok legal _ done_ todo order
      have lens:=archived z.before ok legal
      have src:z.z.rooted.length≤q.bytes N:=by change z.before.r.source.length≤_;omega
      have pay: G*(z.z.rooted.length+1)^g≤P:=
        (Nat.mul_le_mul_left G (Nat.pow_le_pow_left (Nat.add_le_add_right src 1) g)).trans shapes
      exact inside z.mesh z.values done_ todo order M W X (height+3) (pay.trans bytes) (pay.trans space_) (pay.trans pt)
    · intro z ok legal yes v j a g
      have same:z.h=h:=ok.1
      exact ⟨same,Logged.child stamp z ok.2 legal (same ▸ root) yes v j a g⟩
  let a:=seed h
  have ok:good a:=⟨rfl,seed_logged h C c S s precision⟩
  have run_:=counted (clocked op good rules a (seed_legal h root) root ok.2.nominal ok)
  change Suspend.Run m.routine M W _ (h.g.E+(height+3)) (enter i (wrap .node h.g.start.source)) (seed h).file at run_
  rw [seed_file] at run_;exact run_

end Paper7.RegionHierarchy.Deployment.Demand.D1Frames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.D1Frames.Core.metered
