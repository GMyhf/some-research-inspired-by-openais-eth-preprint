import Paper7.NativeDfsOriginValue
/-! The ordinary archive realizes the tensor recurrence on each
actual child. Old tensors retain their exact integral value on
every port word. Every new vertex is the fixed representative of
the typed packet value at that ticket's creation precision. -/
noncomputable section
namespace Paper7.NativeDfsActive.History
open NativeDfsControl.Files NativeDfsNetwork NativeDfsNetwork.Directory NativeDfsNetwork.Directory.Creation NativePhysicalSlots.Packing
open NativeDfsLagrange.Original

theorem common_value (h:Direct.Problem) (s e:ℕ) (bits:Word)
    (a b:Site) (i j:ℕ) (ai:i<a.limit h.g) (bj:j<b.limit h.g)
    (sa:(a.stamp h.g).scale=s) (ea:(a.stamp h.g).ell=e)
    (sb:(b.stamp h.g).scale=s) (eb:(b.stamp h.g).ell=e)
    (same:a=b) (index_:i=j):
    transport sa ea (a.value h i ai bits)=transport sb eb (b.value h j bj bits):=by
  cases same;cases index_;rfl

theorem old_value (h:Direct.Problem) (z:Ticket) (hist:Trace h.g z.q.z.node)
    (ok:Consistent h.g z.q.z.node hist) (v:Fin (childV z.q.r z.q.c z.q.g)) (bits:Word):
    value h z.next (next h.g z hist) (ok.descend h.g z) (Fin.castAdd z.next.graph.H v) bits=
      value h z.q.z.node hist ok (parentID z.q.r z.q.c z.q.g ((oldNumber z.q.r z.q.c z.q.g).symm v)) bits:=by
  let q:=z.q
  let from_:=parentID q.r q.c q.g ((oldNumber q.r q.c q.g).symm v)
  let ref_:=q.z.origins from_.val
  have eq:q.origins v.val=ref_:=old_ref q v
  have prev:ref_.1≤q.s.depth:=(hist.atVertex from_).1
  apply common_value
  · change setAt hist.site (q.s.depth+1) (.packet z) (q.origins v.val).1=hist.site ref_.1
    rw [eq,setAt,if_neg (by omega)]
  · exact congrArg Prod.snd eq

theorem new_value (h:Direct.Problem) (z:Ticket) (hist:Trace h.g z.q.z.node)
    (ok:Consistent h.g z.q.z.node hist) (v:Fin z.names) (bits:Word):
    value h z.next (next h.g z hist) (ok.descend h.g z) (Fin.natAdd z.next.graph.V v) bits=
      Placed.birthIntegral _ (PermissionModulusLift.monic z.q.s.scale) (real_degree z.q.s.scale)
        (((Birth.mk z v).create bits).entry):=by
  let q:=z.q
  let n:=childV q.r q.c q.g
  have eq:q.origins (n+v.val)=(q.s.depth+1,v.val):=by
    rw [new_ref q _ (Nat.le_add_right ..),Nat.add_sub_cancel_left]
  change _=transport (s:=q.s.scale) (e:=z.visit.ell) rfl rfl ((Site.packet z).value h v.val v.isLt bits)
  let id:=Fin.natAdd z.next.graph.V v
  let rec_:=next h.g z hist
  let old_:=z.next.origin id.val
  let extent:=rec_.atVertex id
  let data:=(ok.descend h.g z).data old_.1 extent.1
  refine common_value h q.s.scale z.visit.ell bits (rec_.site old_.1) (.packet z) old_.2 v.val extent.2.1 v.isLt data.scale data.ell rfl rfl ?_ ?_
  · change setAt hist.site (q.s.depth+1) (.packet z) (q.origins (n+v.val)).1=.packet z
    rw [eq,setAt,if_pos rfl]
  · exact congrArg Prod.snd eq

theorem root_value (h:Direct.Problem) (v:Fin (h.g.V+h.g.H)) (bits:Word):
    value h h.g.start.node (initial h.g) (Consistent.root h.g) v bits=
      Placed.rootIntegral _ h.g.ell (h.entry v bits):=rfl

end Paper7.NativeDfsActive.History
#print axioms Paper7.NativeDfsActive.History.old_value
#print axioms Paper7.NativeDfsActive.History.new_value
