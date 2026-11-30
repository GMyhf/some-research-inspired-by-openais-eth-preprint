import Paper7.NativeDfsLocalWorkspace
import Paper7.NativeDfsPrimitiveBudgets
import Paper7.NativeDfsTimeEnvelope
/-! Uniform time, workspace and byte widths for the actual steps of
the original recursive controller. The archived callback is always
executed at its creation width. -/
noncomputable section
namespace Paper7.NativeDfsActive.History
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines NativeDfsControl.StackFile
open Control Meter Storage CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem wrapped_node (x:Word):(wrap .node x).length=x.length+2:=by
  simp only [wrap,Phase.id,Fields.unary,List.length_cons,List.length_append,List.length_replicate,List.length_nil];omega

theorem metered (D:Decider) (d:Fin D.k) (C c:ℕ):∃node:Routine,∃K A e:ℕ,∀(h:Direct.Problem) (T W:ℕ),
    RootBounds h.g C→h.g.p≤c*(h.g.s+1)→h.valid D d T W→
    let P:=A*(h.source.length+1)^e
    h.out.length≤P ∧ Run (Permit node P (Rate.localTime P T (Rate.localFactor C c) h.g.s h.g.delta) (P+256*W))
      (wrap .node h.g.start.source) h.out (Rate.clock K h.g.s (h.g.s/h.g.delta).log2 0) h.g.E:=by
  obtain ⟨Z,z,J,j,direct⟩:=generated D d
  let leaf:Routine:=⟨Z,z⟩;let L:=Depth.threshold C
  have pos:0<L:=by change 0<(131072*C+4)^2;positivity
  obtain ⟨node,B,b,step⟩:=node_operation L pos leaf
  obtain ⟨S,s,stamp⟩:=Storage.birth
  obtain ⟨U,u,data⟩:=source_limit C c S s
  obtain ⟨H,t,enter⟩:=Sweep.begin_.size_bound
  obtain ⟨F,f,inside⟩:=active_words node
  let q:Primitive:=⟨U,u,H,t,F,f,J,j,B,b⟩
  obtain ⟨A,e,total⟩:=q.polynomial
  obtain ⟨K,clocked⟩:=clocked_tree C c
  refine ⟨node,K,A,e,?_⟩;intro h T W root cap valid
  let N:=R h.g;let P:=A*(N+1)^e;let X:=Rate.localTime P T (Rate.localFactor C c) h.g.s h.g.delta
  let op:=Permit node P X (P+256*W)
  let good:=fun a:Leaf=>a.h=h ∧ Logged C c S s a
  have pay:q.total N≤P:=total N
  obtain ⟨extent,event_,shapes,extSpace,extTime⟩:=q.covers pay
  have archived (a:Leaf) (ok:good a) (legal:Legal a):
      a.r.source.length+a.r.leaf.source.length+a.file.length≤q.bytes N:=by
    have seen:=data a legal ok.2;rw [ok.1] at seen;exact seen
  have legal_node {a:Leaf} {evt:Event} {t w:ℕ} (seen:good a) (legal:Legal a)
      (code:evt.code.length≤q.event N) (tr:NodeOp L leaf a.r evt t w)
      (timed:(t:ℝ)≤(q.repetitions N:ℝ)*(T+1:ℕ)*Rate.gain (Rate.localFactor C c) h.g.s h.g.delta)
      (sp:w≤q.direct N+256*W):op (wrap .node a.r.source) evt:=by
    have len:=archived a seen legal;have inp:a.r.source.length≤q.bytes N:=by omega
    obtain ⟨v,vt,ret⟩:=step tr
    let cost:=B*(a.r.source.length+evt.code.length+1)^b
    have over:cost≤q.dispatch N:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add inp code) 1) b)
    have tx:v≤X:=Rate.add_clock extTime (vt.trans (Nat.add_le_add_right over t)) timed
    refine ⟨?_,code.trans event_,v,tx,cost+w,?_,Transfer.nodeCall _ _ _ _ ret⟩
    · rw [wrapped_node];omega
    · omega
  have rules:Transitions op C good:=by
    constructor
    · intro a ok legal off
      obtain ⟨v,vt,ret⟩:=direct a T W (ok.1 ▸ valid)
      let cost:=J*(a.r.leaf.source.length+1)^j
      have len:=archived a ok legal
      have cp:cost≤q.direct N:=Nat.mul_le_mul_left J (Nat.pow_le_pow_left (by omega:a.r.leaf.source.length+1≤q.bytes N+1) j)
      have verts:=original_sites a legal;rw [ok.1] at verts
      have overhead:6*(cost+784*(a.n.graph.V+a.n.graph.H+1))≤q.repetitions N:=
        Nat.mul_le_mul_left 6 (Nat.add_le_add cp (Nat.mul_le_mul_left 784 (Nat.add_le_add_right verts 1)))
      have estimate:=Rate.leaf_fee a legal (ok.1 ▸ root) ok.2 off cost T
      rw [ok.1] at estimate
      have order_:(v:ℝ)≤(q.repetitions N:ℝ)*(T+1:ℕ)*Rate.gain (Rate.localFactor C c) h.g.s h.g.delta:=
        (Nat.cast_le.mpr vt).trans (estimate.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr overhead) (Nat.cast_nonneg _)) (zero_le_one.trans (Rate.gain_one ..))))
      apply legal_node ok legal _ (.ended a.r (legal.input (ok.1 ▸ root)) off a.file v _ ret) order_ (Nat.add_le_add_right cp _)
      change (true::a.file).length≤q.event N
      rw [List.length_cons];unfold Primitive.event;omega
    · intro b ok legal yes
      have len:=archived b.before ok legal
      have src:b.z.rooted.length≤q.bytes N:=by change b.before.r.source.length≤_;omega
      have eventSize:(beginEvent b.z).code.length≤q.event N:=by
        have generated: (beginEvent b.z).code.length≤H*(q.bytes N+1)^t:=
          (enter b.z).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right src 1) _))
        unfold Primitive.event;change _≤q.bytes N+4+H*(q.bytes N+1)^t;omega
      apply legal_node ok legal eventSize (.entered b.before.r (legal.input (ok.1 ▸ root)) yes b.z rfl) _ (Nat.zero_le _)
      rw [Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (zero_le_one.trans (Rate.gain_one ..))
    · intro b ok legal _ done_ todo order
      have len:=archived b.before ok legal
      have src:b.z.rooted.length≤q.bytes N:=by change b.before.r.source.length≤_;omega
      exact inside b.mesh b.values done_ todo order P X (P+256*W)
        ((Nat.mul_le_mul_left F (Nat.pow_le_pow_left (Nat.add_le_add_right src 1) f)).trans shapes)
    · intro b ok legal yes t j a g
      have same:b.h=h:=ok.1
      exact ⟨same,Logged.child stamp b ok.2 legal (same ▸ root) yes t j a g⟩
  let a:=seed h
  have init:good a:=⟨rfl,seed_logged h C c S s cap⟩
  have legal:=seed_legal h root
  have exec:=clocked op good rules a legal root init.2.nominal init
  have len:=archived a init legal
  have out:a.file.length≤P:=by omega
  change Run op (wrap .node h.g.start.source) (seed h).file _ h.g.E at exec
  change (seed h).file.length≤P at out
  rw [seed_file] at out exec;exact ⟨out,exec⟩

end Paper7.NativeDfsActive.History
#print axioms Paper7.NativeDfsActive.History.metered
