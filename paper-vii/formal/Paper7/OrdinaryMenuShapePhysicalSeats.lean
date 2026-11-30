import Paper7.OrdinaryMenuShapeBaselineSeats
import Paper7.OrdinaryMenuSourceEndpoints

/-! Each full packet seat indexes the same numbered ordinary half-wire
and the same two physical endpoints throughout a public linear layout. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Shape
open SourceSeats Layout

def occupiedNumber (a b:List ℕ) (q:SeatFiles.Split):ℕ:=
  if h:q.basic=true then seatNumber a b (SeatFiles.Split.oldEnt ⟨q,h⟩)
  else
    let marked:SeatFiles.Split.New:=⟨q,Bool.eq_false_iff.mpr h⟩
    a.length+((SeatFiles.Split.markedPort marked).2.toNat+2*SeatFiles.Split.name_ marked)

theorem actual_wire (v:Layout.Site):
    (id_ v).val=occupiedNumber (tags v.1.p false) (tags v.1.p true) (entry v):=by
  by_cases h:basic v=true
  · let z:Layout.Old:=⟨v,h⟩
    have atEntry:(entry v).basic=true:=h
    rw [occupiedNumber,dif_pos atEntry]
    exact (Layout.original z).trans (actual_seat (baseSlot z))
  · let z:Layout.New:=⟨v,Bool.eq_false_iff.mpr h⟩
    have atEntry:¬(entry v).basic=true:=h
    rw [occupiedNumber,dif_neg atEntry]
    simpa only [tags,List.length_ofFn] using Layout.signed z

private theorem same_entry {a a' h h':ℕ} (aa:a=a') (hh:h=h') (pa:0<a) (pb:0<a')
    (i:Fin (seats a 64 (2*OrdinaryMenu.baselineQuarter a h)).n) (j:Fin (seats a' 64 (2*OrdinaryMenu.baselineQuarter a' h')).n)
    (eq_:i.val=j.val):
    (⟨a,h,pa,(seats a 64 (2*OrdinaryMenu.baselineQuarter a h)).name i⟩:SeatFiles.Split)=
      ⟨a',h',pb,(seats a' 64 (2*OrdinaryMenu.baselineQuarter a' h')).name j⟩:=by
  subst a'
  subst h'
  cases Fin.ext eq_
  rfl

def endpoints (g:LabelFiles.Graph)(j:ℕ):ℕ×ℕ:=
  (if h:j<g.E then (g.x ⟨j,h⟩).val else g.V+(j-g.E),j/2)

theorem wire_endpoints (v:Layout.Site):((leftID v).val,(rightID v).val)=endpoints (old v.1.p) (id_ v).val:=
  Prod.ext (Layout.endpoint v.1 (actualWire v)).2 (Layout.endpoint v.1 (actualWire v)).1

theorem public_seat (u v:Layout.Site) (graph_:old u.1.p=old v.1.p) (level:lam u.1.p=lam v.1.p)
    (seat:u.2.val=v.2.val):
    (id_ u).val=(id_ v).val ∧ ((leftID u).val,(rightID u).val)=((leftID v).val,(rightID v).val):=by
  have a:ar u.1.p=ar v.1.p:=congrArg LabelFiles.Graph.a graph_
  have h:blocks u.1.p=blocks v.1.p:=congrArg₂ OrdinaryMenu.batches level a
  have which:entry u=entry v:=same_entry a h u.1.pos v.1.pos u.2 v.2 seat
  have single:(id_ u).val=(id_ v).val:=by
    rw [actual_wire u,actual_wire v,which,full_classes _ _ graph_ level false,full_classes _ _ graph_ level true]
  exact ⟨single,(wire_endpoints u).trans ((congrArg₂ endpoints graph_ single).trans (wire_endpoints v).symm)⟩

#print axioms actual_wire
#print axioms wire_endpoints
#print axioms public_seat
end Paper7.OrdinaryMenuPublic.LiteralFiles.Shape
