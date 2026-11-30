import Paper7.OrdinaryMenuSourceSeats

/-! The raw physical wire order is all original half-edges, all
baseline unit half-edges, then all marker half-edges. This is the same
wire used by the signed host, independently of the coefficient ring. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic
open SourceSeats SourceFormula SourceFilling SourceHost NativeNetwork NativePackets MarkerHost
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open scoped Classical
attribute [local irreducible] Prints Computes
namespace Order
variable {X Y:Type} (x:Order X)(y:Order Y)
theorem inLeft (k:X):((x.sum y).name.symm (.inl k)).val=(x.name.symm k).val:=rfl
theorem inRight (k:Y):((x.sum y).name.symm (.inr k)).val=x.n+(y.name.symm k).val:=rfl
theorem prodBit (u:X)(b:Bool):((x.prod bool).name.symm (u,b)).val=b.toNat+2*(x.name.symm u).val:=by cases b <;>rfl
end Order
namespace LiteralFiles.Layout
abbrev baselineNames_(q:Layout):=baselineNames q.p
abbrev markedNames(q:Layout):=unitNames q.a q.h
abbrev allNames(q:Layout):=(baselineNames_ q).sum (q.markedNames.prod Order.bool)
abbrev baseGraph_ (q:Layout):=OrdinaryMenu.baseline (h:=q.h) (sideOwner q.p.F) (rows q.p) (cols q.p)
  (SourceFormula.physicalTable q.p.F (fun _ _=>(1:ℤ)))
def actualWire (v:Site):=(MarkedSeats.wire (halves (h:=v.1.h) v.1.pos) v.1.baseGraph_
  (base (sideOwner v.1.p.F) (rows v.1.p) (cols v.1.p) v.1.room (places v.1.p))) (v.1.places_.name v.2)
def id_(v:Site):=(allNames v.1).name.symm (actualWire v)
private theorem splitLeft {a r b b₀ h:ℕ} (q:Copies b≃Copies b₀⊕(Fin h×MarkerBatch.Batch a))
    (z:Seat a r b) (c:Copies b₀) (e:q z.1.2=.inl c):
    MarkedSeats.splitSeats q z=.inl ((z.1.1,c),z.2):=by
  rcases z with ⟨⟨u,v⟩,x⟩
  change q v=Sum.inl c at e
  simp only [MarkedSeats.splitSeats,Equiv.coe_fn_mk,e]
private theorem splitRight {a r b b₀ h:ℕ} (q:Copies b≃Copies b₀⊕(Fin h×MarkerBatch.Batch a))
    (z:Seat a r b) (m:Fin h×MarkerBatch.Batch a) (e:q z.1.2=.inr m):
    MarkedSeats.splitSeats q z=.inr ((MarkedSeats.key a r h).symm (z.1.1,m.1),z.2,m.2):=by
  rcases z with ⟨⟨u,v⟩,x⟩
  change q v=Sum.inr m at e
  simp only [MarkedSeats.splitSeats,Equiv.coe_fn_mk,e]
private theorem splitOld (p:SeatFiles.Split.Old):p.val.full=.inl (SeatFiles.Split.oldEnt p).z:=
  splitLeft _ _ _ (SeatFiles.Split.old_eq p)
private theorem splitNew (p:SeatFiles.Split.New):
    p.val.full=.inr ((MarkedSeats.key p.val.a 64 p.val.h).symm (p.val.z.1.1,(SeatFiles.Split.batch p).1),
      p.val.z.2,(SeatFiles.Split.batch p).2):=splitRight _ _ _ (SeatFiles.Split.new_eq p)
theorem old_wire(v:Old):actualWire v.val=.inl (baseSlot v).packed:=by
  change (Equiv.sumCongr _ MarkedSeats.portEquiv) (orig v).val.full=_
  rw [splitOld (orig v)]
  rfl
theorem signed_wire(v:New):actualWire v.val=.inr (SeatFiles.Split.markedPort (mark v)):=by
  change (Equiv.sumCongr _ MarkedSeats.portEquiv) (mark v).val.full=_
  rw [splitNew (mark v)]
  rfl
theorem original (v:Old):(id_ v.val).val=(baseSlot v).rawID.val:=by unfold id_;rw [old_wire,Order.inLeft];rfl
theorem signed (v:New):(id_ v.val).val=baselineWidth v.val.1.p+
    ((SeatFiles.Split.markedPort (mark v)).2.toNat+2*SeatFiles.Split.name_ (mark v)):=by
  unfold id_
  rw [signed_wire,Order.inRight]
  exact congrArg (v.val.1.baselineNames_.n+·) (Order.prodBit v.val.1.markedNames
    (SeatFiles.Split.markedPort (mark v)).1 (SeatFiles.Split.markedPort (mark v)).2)
theorem number:Num site (fun x=>(id_ x).val):=by
  apply chooseOn site _ basic unmarked
  · exact baseline.congr (fun v=>congrArg tally (original v).symm)
  · let s:=site∘(Subtype.val:New→Site)
    let qty:Num s (fun v=>baselineWidth v.val.1.p):=((copy site).first.then_ (baseline_width.reindex (fun x:Site=>x.1.p))).reindex Subtype.val
    have flag:=NativeDfsLeaf.MaskFile.choose marked_bit (constant s (tally 1)) (constant s (tally 0))
    have side:Num s (fun v=>(SeatFiles.Split.markedPort (mark v)).2.toNat):=by
      apply flag.congr
      intro v
      change (if (SeatFiles.Split.markedPort (mark v)).2 then tally 1 else tally 0)=tally (SeatFiles.Split.markedPort (mark v)).2.toNat
      cases (SeatFiles.Split.markedPort (mark v)).2 <;>rfl
    exact (Capped.totalize (plus qty.computes (plus side.computes (mul (const s 2) marker.computes)))).congr
      (fun v=>congrArg tally (signed v).symm)
end LiteralFiles.Layout
end Paper7.OrdinaryMenuPublic
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.signed_wire
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.number
