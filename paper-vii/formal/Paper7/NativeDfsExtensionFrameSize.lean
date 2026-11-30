import Paper7.NativeDfsExtensionMeshRun
import Paper7.NativeDfsLocalWorkspace
/-! The checked physical forms have polynomial size in a parent source and
its chosen modulus. Shared geometry bounds control the original cursor
windows even at an exponentially large step index. -/
noncomputable section
namespace Paper7.NativeDfsExtension.Space
open NativeDfsControl NativeDfsControl.Files
open NativeDfsActive (pointStream wrap)
open NativeDfsActive.Storage (Small area flat_cost table_append)
open NativeDfsActive.Control (prefixValue)
open NativeDfsOrigin.Table CircuitLanguages CircuitLanguages.Preparation
open Contour Physical
theorem coefficients {α:Type} {N B:α→ℕ} (h:NativeDfsActive.Storage.Small N B):
    ∃C k:ℕ,∀x,B x≤C*(N x+1)^k:=h

attribute [local irreducible] NativeDfsActive.Storage.Small recordFile NativeDfsActive.Parent.rooted NativeDfsActive.NodePoint.bank

structure Part where
  z : MeshPlan
  vs : z.V
  done_ : List z.p.points
  todo : List z.p.points
  first_ : done_.length≤z.p.order.length
  last_ : todo.length≤z.p.order.length
abbrev Part.root (r:Part):=r.z.p.rooted.length+r.z.field.e
abbrev Part.bytes (r:Part):=recordFile (r.done_.flatMap (r.z.entries r.vs))
abbrev Part.remaining (r:Part):=pointStream r.todo
abbrev Part.tail (r:Part):=Files.pair r.remaining r.bytes
abbrev Part.current (r:Part):=r.z.sweep r.todo (r.done_.flatMap (r.z.entries r.vs))
theorem Part.parent_size : Small Part.root (fun r=>r.z.p.rooted.length):=(Small.same _).of_le (fun _=>Nat.le_add_right ..)
theorem Part.degree_size : Small Part.root (fun r=>r.z.field.e):=(Small.same _).of_le (fun _=>Nat.le_add_left ..)
theorem Part.mod_size : Small Part.root (fun r=>r.z.field.bytes.length):=by
  simpa only [BinaryProfile.bytes,List.length_ofFn,Fintype.card_fin] using Part.degree_size

structure Mark where
  part:Part
  t:part.z.p.points
abbrev Mark.root (r:Mark):=r.part.root
abbrev Mark.q (r:Mark):=r.part.z.q r.t
abbrev Mark.sampled (r:Mark):=r.part.z.sampled r.part.vs r.t
theorem Mark.point_size : Small Mark.root (fun r=>r.q.q.node.file.length):=
  Small.point (u:=fun r:Mark=>r.q.q.node) (Part.parent_size.reindex Mark.part)
theorem ranges {α:Type} (root:α→ℕ) (m:α→MeshPoint) (j:α→ℕ)
    (deg:Small root (fun r=>(m r).profile.e))
    (width:Small root (fun r=>(m r).node.sheet 7)) (count:Small root j):
    Small root (fun r=>(samples (m r).profile ((m r).node.sheet 7) (j r) (m r).y).length):=by
  apply (count.mul (deg.mul width)).of_le
  intro r;unfold samples
  have h:=flat_cost (List.range (j r)) (fun i=>data (m r).profile.toProfile ((m r).y i)) ((m r).profile.e*(m r).node.sheet 7)
    (fun i=>(bit_length (m r).profile.toProfile ((m r).y i)).le)
  simpa only [List.length_range] using h
theorem Mark.table_size : Small Mark.root (fun r=>r.sampled.chart.table.length):=by
  have base:=Part.parent_size.reindex Mark.part
  have val:=ranges Mark.root Mark.sampled (fun r=>r.q.q.N) (Part.degree_size.reindex Mark.part)
    (Small.pointField (u:=fun r:Mark=>r.q.q.node) base 7) (Small.pointField (u:=fun r:Mark=>r.q.q.node) base 8)
  exact val
theorem Mark.sampled_size : Small Mark.root (fun r=>r.sampled.file.length):=
  (Part.mod_size.reindex Mark.part).pair (Mark.point_size.pair Mark.table_size)
theorem Mark.rows_size : Small Mark.root (fun r=>(recordFile (r.part.z.entries r.part.vs r.t)).length):=
  Mark.sampled_size.written (MeshPoint.collected.reindex Mark.sampled)
theorem order_size:Small Part.root (fun r:Part=>r.z.p.order.length):=by
  have e:Small Part.root (fun r=>r.z.p.site.E):=Part.parent_size.dimensions 0
  exact ((Small.const _ 2).mul e).of_le (fun r=>(NativeDfsActive.Rate.orderSize r.z.p).trans (Nat.mul_le_mul_left 2 (area r.z.p)))
theorem remaining_size:Small Part.root (fun r:Part=>r.remaining.length):=by
  have n:=order_size.of_le (b:=fun r=>r.todo.length) Part.last_
  have each_:Small Part.root (fun r:Part=>2*2^r.z.p.site.a+1):=by
    have e:Small Part.root (fun r=>r.z.p.site.E):=Part.parent_size.dimensions 0
    exact ((Small.const _ 2).mul (e.of_le (fun r=>area r.z.p))).add (Small.const _ 1)
  apply (n.mul each_).of_le;intro r;apply flat_cost;intro t
  simp only [Fields.unary,List.length_append,List.length_replicate,List.length_singleton]
  exact Nat.add_le_add_right ((ZMod.val_lt t.val).le.trans_eq (pow_succ' ..)) 1
theorem table_size:Small Part.root (fun r:Part=>r.bytes.length):=by
  obtain ⟨C,e,each_⟩:=coefficients Mark.rows_size
  apply ((order_size.of_le Part.first_).mul ((Small.same Part.root).polynomial C e)).of_le
  intro r;change (recordFile (r.done_.flatMap (r.z.entries r.vs))).length≤_
  rw [table_append];exact flat_cost _ _ _ (fun t=>each_ ⟨r,t⟩)
theorem tail_size:Small Part.root (fun r:Part=>r.tail.length):=remaining_size.pair table_size
theorem sweep_size:Small Part.root (fun r:Part=>r.current.source.length):=
  Part.mod_size.pair (Part.parent_size.supplement.1.pair (remaining_size.pair (Part.parent_size.supplement.2.pair table_size)))
theorem recovery_size:Small Part.root (fun r:Part=>(endSource (r.z.finished (r.done_.flatMap (r.z.entries r.vs)))).length):=
  Part.mod_size.pair (Part.parent_size.supplement.1.pair table_size)
abbrev Mark.return_ (r:Mark):=r.part.z.reply r.part.vs r.t r.part.todo (r.part.done_.flatMap (r.part.z.entries r.part.vs))
theorem point_reply_size:Small Mark.root (fun r:Mark=>r.return_.source.length):=by
  have base:=Part.parent_size.reindex Mark.part
  exact (Part.mod_size.reindex Mark.part).pair ((Mark.point_size.pair Mark.table_size).pair
    ((base.supplement (p:=fun r:Mark=>r.part.z.p)).2.pair (tail_size.reindex Mark.part)))
end Paper7.NativeDfsExtension.Space
