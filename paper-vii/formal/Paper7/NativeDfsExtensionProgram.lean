import Paper7.NativeDfsExtensionCuts
import Paper7.NativeDfsExtensionRootBound
import Paper7.NativeDfsExtensionPrice
import Paper7.NativeDfsOriginalMeter
/-! The full chosen-order run charges every emitted source and event,
every local archive access and every original external callback. Only
geometric counts enter the exponent of the root's uniform time bound. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines NativeDfsActive
open NativeDfsActive.History (RootBounds Legal)
open NativeDfsActive.Meter (Run)
open NativeDfsActive.Storage (Primitive)
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem metered (D:Decider) (d:Fin D.k) (C c:ℕ):∃node:Routine,∃K A e:ℕ,∀{g}(h:Input g) (T W:ℕ),
    (root:RootBounds g C)→g.p≤c*(g.s+1)→h.valid D d T W→
    let P:=A*(h.source.length+1)^e
    (h.initial root.precision).file.length≤P ∧ Run
      (Controller.Permit Physical.program node P (Rate.localTime P T (Rate.localFactor C c) g.s g.delta) (P+256*W))
      (wrap .node (h.initial root.precision).frame.file) (h.initial root.precision).file
      (Rate.clock K g.s (g.s/g.delta).log2 0) g.E:=by
  obtain ⟨Z,z,J,j,direct⟩:=generated D d
  let leaf:Routine:=⟨Z,z⟩;let L:=Depth.threshold C
  have pos:0<L:=by change 0<(131072*C+4)^2;positivity
  obtain ⟨node,B,b,step⟩:=Physical.node_operation L pos leaf
  obtain ⟨S,s,old⟩:=Storage.birth
  obtain ⟨V,v,stamp⟩:=stamp_bound
  obtain ⟨U,u,limits⟩:=Past.budget C c S s V v
  obtain ⟨H,t,enter⟩:=Physical.Begin.action.size_bound
  obtain ⟨F,f,inside⟩:=Space.active_words node
  let q:Primitive:=⟨U,u,H,t,F,f,J,j,B,b⟩
  obtain ⟨A,e,total⟩:=q.polynomial
  obtain ⟨K,clocked⟩:=clocked_tree C c
  refine ⟨node,K,A,e,?_⟩;intro g h T W root cap valid
  let N:=h.source.length;let P:=A*(N+1)^e;let X:=Rate.localTime P T (Rate.localFactor C c) g.s g.delta
  let op:=Controller.Permit Physical.program node P X (P+256*W)
  let good:=fun a:Stop=>a.input.valid D d T W ∧ Logged C c S s V v a ∧ a.input.source.length=N ∧
    RootBounds a.geo.h.g C ∧ a.geo.h.g.s=g.s ∧ a.geo.h.g.delta=g.delta
  have pay:q.total N≤P:=total N
  obtain ⟨extent,event_,shapes,extSpace,extTime⟩:=q.covers pay
  have archived (a:Stop) (ok:good a) (legal:Legal a.geo):
      a.frame.file.length+a.frame.job.source.length+a.file.length+a.input.profile.e≤q.bytes N:=by
    have seen:=limits ⟨a,legal,ok.2.1⟩
    change a.frame.file.length+a.frame.job.source.length+a.file.length+a.input.profile.e≤U*(a.input.source.length+1)^u at seen
    exact seen.trans_eq (congrArg (fun n:ℕ=>U*(n+1)^u) ok.2.2.1)
  have legal_node {a:Stop} {evt:Event} {t w:ℕ} (seen:good a) (legal:Legal a.geo)
      (code:evt.code.length≤q.event N) (tr:Physical.NodeOp L leaf a.frame evt t w)
      (timed:(t:ℝ)≤(q.repetitions N:ℝ)*(T+1:ℕ)*Rate.gain (Rate.localFactor C c) g.s g.delta)
      (sp:w≤q.direct N+256*W):op (wrap .node a.frame.file) evt:=by
    have len:=archived a seen legal;have inp:a.frame.file.length≤q.bytes N:=by omega
    obtain ⟨u,vt,ret⟩:=step tr
    let cost:=B*(a.frame.file.length+evt.code.length+1)^b
    have over:cost≤q.dispatch N:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add inp code) 1) b)
    have tx:u≤X:=Rate.add_clock extTime (vt.trans (Nat.add_le_add_right over t)) timed
    refine ⟨?_,code.trans event_,u,tx,cost+w,?_,Controller.Transfer.nodeCall _ _ _ _ ret⟩
    · rw [History.wrapped_node];omega
    · omega
  have rules:Transitions op C good:=by
    constructor
    · intro a ok legal off
      obtain ⟨u,ut,ret⟩:=direct a T W ok.1
      let cost:=J*(a.frame.job.source.length+1)^j
      have len:=archived a ok legal
      have cp:cost≤q.direct N:=Nat.mul_le_mul_left J (Nat.pow_le_pow_left (by omega:a.frame.job.source.length+1≤q.bytes N+1) j)
      have gn:a.geo.h.g.source.length≤N:=(root_components a.input).1.trans_eq ok.2.2.1
      have verts: a.n.graph.V+a.n.graph.H≤38*N:=(Storage.original_sites a.geo legal).trans (Nat.mul_le_mul_left 38 gn)
      have overhead:6*(cost+784*(a.n.graph.V+a.n.graph.H+1))≤q.repetitions N:=
        Nat.mul_le_mul_left 6 (Nat.add_le_add cp (Nat.mul_le_mul_left 784 (Nat.add_le_add_right verts 1)))
      have estimate:=Rate.leaf_fee a.geo legal ok.2.2.2.1 ok.2.1.geometry off cost T
      rw [ok.2.2.2.2.1,ok.2.2.2.2.2] at estimate
      have order_:(u:ℝ)≤(q.repetitions N:ℝ)*(T+1:ℕ)*Rate.gain (Rate.localFactor C c) g.s g.delta:=
        (Nat.cast_le.mpr ut).trans (estimate.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr overhead) (Nat.cast_nonneg _)) (zero_le_one.trans (Rate.gain_one ..))))
      apply legal_node ok legal _ (.ended a.frame (legal.input ok.2.2.2.1) off a.file u _ ret) order_ (Nat.add_le_add_right cp _)
      change (true::a.file).length≤q.event N
      rw [List.length_cons];unfold Primitive.event;omega
    · intro b ok legal yes
      have len:=archived b.stop ok legal
      have src:b.start.source.length≤q.bytes N:=by rw [←b.begins];omega
      have eventSize:(Physical.beginEvent b.start).code.length≤q.event N:=by
        have generated:(Physical.beginEvent b.start).code.length≤H*(q.bytes N+1)^t:=
          (enter b.start).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right src 1) t))
        unfold Primitive.event;change _≤q.bytes N+4+H*(q.bytes N+1)^t;omega
      apply legal_node ok legal eventSize (.entered b.stop.frame (legal.input ok.2.2.2.1) yes b.start b.begins) _ (Nat.zero_le _)
      rw [Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (zero_le_one.trans (Rate.gain_one ..))
    · intro b ok legal _ done_ todo order
      have len:=archived b.stop ok legal
      have src:b.start.source.length≤q.bytes N:=by rw [←b.begins];omega
      have both:b.plan.p.rooted.length+b.plan.field.e≤q.bytes N:=by
        change (Files.pair b.field.bytes b.parent.rooted).length≤q.bytes N at src
        simp only [NativeDfsLeaf.Product.pair_size,BinaryProfile.bytes,List.length_ofFn] at src
        change b.parent.rooted.length+(b.field.n+1)≤q.bytes N;omega
      exact inside b.plan b.values done_ todo order P X (P+256*W)
        ((Nat.mul_le_mul_left F (Nat.pow_le_pow_left (Nat.add_le_add_right both 1) f)).trans shapes)
    · intro b ok legal yes t j a g
      exact ⟨ok.1,ok.2.1.descend old stamp b legal ok.2.2.2.1 yes t j a g,ok.2.2⟩
  let start:=h.initial root.precision
  have init:good start:=⟨valid,logged_root h root.precision C c S s V v cap,rfl,root,rfl,rfl⟩
  have legal:=History.seed_legal h.shadow root
  have exec:=clocked op good rules start legal root init.2.1.geometry.nominal init
  have len:=archived start init legal
  exact ⟨by change start.file.length≤P;omega,exec⟩
end Paper7.NativeDfsExtension
