import Paper7.DenseSpecifiedRequest

/-! Every word of a selected child packet is produced from the real
measurement, its issued address, and the two raw numerical banks.
The single coefficient callback is the printed target evaluator. -/
noncomputable section
namespace Paper7.DenseChild.Packet
open DenseCreation NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeDfsActive NativeDfsNetwork NativeDfsNetwork.PacketPorts MainUniform MainUniform.Numbers DensePacketRing
attribute [local irreducible] Computes Prints
set_option maxHeartbeats 650000

abbrev Item:=LocalSum.Item calculation
abbrev x_ (z:Item):Packet:=z.1
abbrev h_ (z:Item):=z.2.1.val
abbrev j_ (z:Item):=z.2.2.val
abbrev sample_ (z:Item):=z.1.sample (h_ z)
abbrev key_:=LocalSum.key ∘ LocalSum.call_ calculation

theorem ctx : Computes key_ (raw ∘ x_) := (copy key_).computes.first.first
theorem mask_ : Computes key_ (Sample.source ∘ sample_) := by
  have bc:=ctx.first
  exact bc.first.both ((bc.then_ (identifier.reindex (birth ∘ x_))).both (copy key_).computes.first.second)
theorem readJob : Computes key_ (Sample.job ∘ sample_):=mask_.then_ (Sample.prepared.computes.reindex sample_)
theorem degree_ : N key_ (fun z=>z.1.E):=ctx.first.first.then_ ((Ticket.parentField 0).computes.reindex (fun z:Item=>z.1.1.ticket))
theorem s_ : N key_ (fun z=>z.1.1.S):=ctx.first.first.then_ ((Ticket.parentField 3).computes.reindex (fun z:Item=>z.1.1.ticket))
theorem w_ : N key_ (fun z=>z.1.1.w):=ctx.first.first.then_ ((Ticket.pointField 7).computes.reindex (fun z:Item=>z.1.1.ticket))
theorem jFile : N key_ j_:=(copy key_).computes.second
theorem edge_ : N key_ (fun z=>(z.1.edge (j_ z)).val) :=
  rem_ (minus jFile (const key_ 1)) degree_ (fun z=>z.1.has_edges)

theorem read_side {α:Type} (src:α→Files.Word) (n:α→ℕ) (left right:(x:α)→Fin (n x)→Bool)
    (num:N src n) (i:(x:α)→Fin (n x)) (idx:N src (fun x=>(i x).val))
    (data_:Computes src (fun x=>List.ofFn (left x)++List.ofFn (right x))) (col:Bool) :
    Computes src (fun x=>[if col then right x (i x) else left x (i x)]) := by
  let list_:=fun x=>List.ofFn (left x)++List.ofFn (right x)
  let j:=fun x=>if col then n x+(i x).val else (i x).val
  have bound(x:α):j x<(list_ x).length:=by
    simp only [list_,List.length_append,List.length_ofFn]
    cases col
    · exact (i x).isLt.trans_le (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left (i x).isLt _
  have ix : N src j:=by cases col <;>first | exact idx | exact plus num idx
  have read:=UniformStream.Raster.read_bit src j list_ (NativeValueOracle.Capped.totalize ix)
    (NativeValueOracle.Capped.totalize data_) bound
  apply read.computes.congr;intro x
  rw [List.getElem?_eq_getElem (bound x),Option.getD_some]
  cases col
  · simp only [j,list_,Bool.false_eq_true,if_false]
    rw [List.getElem_append_left (by simpa only [List.length_ofFn] using (i x).isLt),List.getElem_ofFn]
  · simp only [j,list_,if_true]
    rw [List.getElem_append_right (by simp only [List.length_ofFn];omega)]
    simp only [List.length_ofFn,Nat.add_sub_cancel_left,List.getElem_ofFn]

theorem flags_file (col:Bool):Computes key_ (fun z=>[z.1.hit col (z.1.edge (j_ z))]) := by
  have f:=readJob.then_ (measuredMasks.computes.reindex (fun z:Item=>(sample_ z).created.req))
  simpa only [hit] using (read_side key_ (fun z=>z.1.E)
    (fun z=>present false z.1.birth.x z.1.birth.y z.1.birth.q.d z.1.birth.q.g z.1.birth.p)
    (fun z=>present true z.1.birth.x z.1.birth.y z.1.birth.q.d z.1.birth.q.g z.1.birth.p)
    degree_ (fun z=>z.1.edge (j_ z)) edge_ f col).congr (fun z=>by cases col <;>rfl)

def bitAt (col:Bool) (z:Item):Bool:=if col then (sample_ z).created.req.X (z.1.edge (j_ z)) else (sample_ z).created.req.Y (z.1.edge (j_ z))
theorem spin_file (col:Bool):Computes key_ (fun z=>[bitAt col z]) :=
  read_side key_ (fun z=>z.1.E) (fun z=>(sample_ z).created.req.Y) (fun z=>(sample_ z).created.req.X)
    degree_ (fun z=>z.1.edge (j_ z)) edge_ (readJob.then_ (expanded.computes.reindex (fun z:Item=>(sample_ z).created.req))) col

def weighted (col:Bool) (z:Item) : z.1.Ring :=
  if z.1.hit col (z.1.edge (j_ z)) then
    if col then (z.1.1.R.weighed z.1.1.w (z.1.edge (j_ z)) (bitAt col z):z.1.Ring)
    else (z.1.1.L.weighed z.1.1.w (z.1.edge (j_ z)) (bitAt col z):z.1.Ring) else 1

theorem unit_ : Computes key_ (fun z=>block z.1.1.S z.1.1.w 1 1):=by
  have n:=Words.nat_word key_ (fun z=>z.1.1.w) (fun _=>1) (fun z=>Nat.one_lt_two_pow z.1.1.positive.ne') w_ (const key_ 1)
  apply (as_element (fun z:Item=>z.1.1.S) (fun z=>z.1.1.w) (fun _=>1) s_ w_ n).congr;intro z
  simp only [Int.cast_one]

theorem weighed_file (col:Bool):Computes key_ (fun z=>block z.1.1.S z.1.1.w 1 (weighted col z)) := by
  let s:=fun z:Item=>z.1.1.S
  let w:=fun z:Item=>z.1.1.w
  let i:=fun z:Item=>z.1.edge (j_ z)
  have physical (side:Bool) (v:Item→SideInput) (id_:∀z,(v z).m=z.1.E)
      (src:Computes key_ (SideInput.fullSource ∘ v)) : Computes key_ (fun z=>
      block (s z) (w z) 1 ((v z).weighed (w z) (Fin.cast (id_ z).symm (i z)) (bitAt side z):z.1.Ring)) := by
    let e:(z:Item)→Fin (v z).m:=fun z=>Fin.cast (id_ z).symm (i z)
    have ev:N key_ (fun z=>(e z).val):=edge_
    have run:=@SideInput.indexed Item key_ v w e (bitAt side) src ev (spin_file side) w_ (fun z=>z.1.1.positive)
    exact @as_element Item key_ s w _ s_ w_ run
  have val (side:Bool) : Computes key_ (fun z=>block (s z) (w z) 1
      (if side then (z.1.1.R.weighed (w z) (i z) (bitAt col z):z.1.Ring)
       else (z.1.1.L.weighed (w z) (i z) (bitAt col z):z.1.Ring))) := by
    cases side
    · exact physical col (fun z=>z.1.1.L) (fun _=>rfl) ctx.second.first
    · exact physical col (fun z=>z.1.1.R) (fun _=>rfl) ctx.second.second
  apply (Loops.choose (flags_file col) (val col) unit_).congr;intro z
  change (if z.1.hit col (i z) then _ else _)=block (s z) (w z) 1 (weighted col z)
  dsimp only [s,w,i,weighted]
  cases h:z.1.hit col (z.1.edge (j_ z)) <;> rfl

theorem coefficient : Timed key_ (fun z=>(sample_ z).created.result) (fun z=>z.1.calculation.fuel) :=
  Timed.pre (NativeValueOracle.Capped.totalize mask_) (Sample.entry.reindex sample_) (fun _=>Nat.zero_lt_succ _)

theorem callback : Timed key_ (LocalSum.reply ∘ LocalSum.call_ calculation) (fun z=>z.1.calculation.fuel) := by
  let target:=fun z:Item=>(sample_ z).created.result
  let back:=fun z:Item=>pair (target z) (key_ z)
  have old:Computes back key_:=(copy back).computes.second
  have row_:=(lt_ (minus jFile (const key_ 1)) degree_)
  have side_:=(Loops.choose row_ (weighed_file false) (weighed_file true))
  have select:=Loops.choose (old.then_ (equals jFile (const key_ 0))) (copy back).computes.first (old.then_ side_)
  have done_ : Prints back (LocalSum.reply ∘ LocalSum.call_ calculation):=by
    apply NativeValueOracle.Capped.totalize (select.congr ?_)
    intro z
    change (if decide (j_ z=0) then target z else if decide (j_ z-1<z.1.E) then _ else _)=block z.1.1.S z.1.1.w 1 (z.1.localFactor (h_ z) (j_ z))
    rw [show target z=block z.1.1.S z.1.1.w 1 (sample_ z).created.entry from entry_bytes ..]
    by_cases first:j_ z=0 <;>by_cases row:j_ z-1<z.1.E <;>simp [first,row,localFactor,weighted,bitAt]
  exact Timed.post coefficient done_ coefficient.short_ (fun _=>Nat.zero_lt_succ _)

end Paper7.DenseChild.Packet
#print axioms Paper7.DenseChild.Packet.callback
