import Paper7.NativeDfsWindowStorage
/-! The saved Hermite table consists of the records of the completed
points exactly once. Its size is polynomial in the parent input,
even when all the sample words contain nonzero values. -/
noncomputable section
namespace Paper7.NativeDfsActive.Storage
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsLeaf Control NativeDfsOrigin.Table
open CircuitLanguages CircuitLanguages.Preparation

structure Part where
  z:Mesh
  vs:z.Values
  done_:List z.p.points
  todo:List z.p.points
  first_:done_.length≤z.p.order.length
  last_:todo.length≤z.p.order.length

abbrev Part.root (r:Part):=r.z.p.rooted.length
abbrev Part.bytes (r:Part):=recordFile (r.done_.flatMap (r.z.entries r.vs))
abbrev Part.remaining (r:Part):=pointStream r.todo
abbrev Part.tail (r:Part):=Files.pair r.remaining r.bytes
abbrev Part.frame (r:Part):=Sweep.mk r.z.p r.todo r.bytes

theorem table_append {q:NativeDfsOrigin.Table.Parent} {α:Type} (xs:List α) (v:α→List (Entry q)):
    recordFile (xs.flatMap v)=xs.flatMap (fun a=>recordFile (v a)):=by
  induction xs with
  | nil=>rfl
  | cons t xs ih=>simp only [List.flatMap_cons,stream_join,ih]

theorem flat_cost {α:Type u} (xs:List α) (f:α→Word) (B:ℕ) (bound:∀i,(f i).length≤B):
    (xs.flatMap f).length≤xs.length*B:=by
  induction xs with
  | nil=>simp
  | cons a l ih=>have one:=bound a;simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul];omega

structure Mark where
  part:Part
  t:part.z.p.points
abbrev Mark.root (r:Mark):=r.part.root
abbrev Mark.q (r:Mark):=r.part.z.probes r.t
abbrev Mark.sampled (r:Mark):=r.part.z.sampled r.part.vs r.t

theorem Mark.point_size:Small Mark.root (fun r=>r.q.node.file.length):=Small.point (u:=fun r:Mark=>r.q.node) (Small.same Mark.root)

theorem Mark.sampled_size:Small Mark.root (fun r=>r.sampled.file.length):=by
  let v:=fun r:Mark=>r.q.node
  have h:Small Mark.root (fun r=>(v r).parent.rooted.length):=Small.same _
  have data_:Small Mark.root (fun r=>r.sampled.data.length):=
    Small.sample (u:=v) (j:=fun r:Mark=>r.q.N) (fun r=>r.sampled.y) h (Small.pointField (u:=v) h 8)
  exact Mark.point_size.pair data_

theorem Mark.rows_size:Small Mark.root (fun r=>recordFile (r.part.z.entries r.part.vs r.t) |>.length):=
  Mark.sampled_size.written (Sampled.collected.reindex Mark.sampled)

theorem order_size:Small Part.root (fun r:Part=>r.z.p.order.length):=by
  have e:Small Part.root (fun r:Part=>r.z.p.site.E):=(Small.same Part.root).dimensions 0
  exact ((Small.const _ 2).mul e).of_le (fun r=>(Rate.orderSize r.z.p).trans (Nat.mul_le_mul_left 2 (area r.z.p)))

theorem remaining_size:Small Part.root (fun r:Part=>r.remaining.length):=by
  have n:=order_size.of_le (b:=fun r=>r.todo.length) Part.last_
  have each_:Small Part.root (fun r:Part=>2*2^r.z.p.site.a+1):=by
    have e:Small Part.root (fun r:Part=>r.z.p.site.E):=(Small.same Part.root).dimensions 0
    exact ((Small.const _ 2).mul (e.of_le (fun r=>area r.z.p))).add (Small.const _ 1)
  apply (n.mul each_).of_le;intro r;apply flat_cost;intro t
  simp only [Fields.unary,List.length_append,List.length_replicate,List.length_singleton]
  exact Nat.add_le_add_right ((ZMod.val_lt t.val).le.trans_eq (pow_succ' ..)) 1

theorem table_size:Small Part.root (fun r:Part=>r.bytes.length):=by
  obtain ⟨C,e,each_⟩:=Mark.rows_size
  apply ((order_size.of_le Part.first_).mul ((Small.same Part.root).polynomial C e)).of_le
  intro r;change (recordFile (r.done_.flatMap (r.z.entries r.vs))).length≤_
  rw [table_append];exact flat_cost _ _ _ (fun t=>each_ ⟨r,t⟩)

theorem tail_size:Small Part.root (fun r:Part=>r.tail.length):=remaining_size.pair table_size

theorem sweep_size:Small Part.root (fun r:Part=>r.frame.source.length):=by
  have basic:Small Part.root (fun r:Part=>r.z.p.rooted.length):=Small.same _
  exact basic.supplement.1.pair (remaining_size.pair (basic.supplement.2.pair table_size))

theorem recovery_size:Small Part.root (fun r:Part=>(r.z.finished (r.done_.flatMap (r.z.entries r.vs))).source.length):=by
  have basic:Small Part.root (fun r:Part=>r.z.p.rooted.length):=Small.same _
  exact basic.supplement.1.pair table_size

theorem point_reply_size:Small Mark.root (fun r:Mark=>(PointReply.mk r.sampled r.part.todo r.part.bytes).source.length):=by
  have basic:Small Mark.root (fun r:Mark=>r.part.z.p.rooted.length):=Small.same _
  exact Mark.sampled_size.pair (basic.supplement.2.pair (tail_size.reindex Mark.part))

end Paper7.NativeDfsActive.Storage
#print axioms Paper7.NativeDfsActive.Storage.table_size
#print axioms Paper7.NativeDfsActive.Storage.point_reply_size
