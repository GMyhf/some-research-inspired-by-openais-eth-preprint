import Paper7.FourCloneMomentPlacement

/-! Every successful seat lookup is the inverse of the public wire's
physical placement. Thus every endpoint seat, not just every marked
wire, is accounted for in the real sparse packet file. -/
namespace Paper7.FourCloneMoment.Seats
open NativePhysicalSlots NativePhysicalSlots.Packing SourceSeats
variable {E a:ℕ} (tag:Fin E→Class a) (m:Fin E→Bool) (live:0<a)
theorem located (p:Class a×Fin (copies tag)) (i:Slot a) {e:Fin E} (hit:at_ tag m live p i=some e):
    place tag m live e=(name tag p.1 p.2,i):=by
  let c:=SourceSeats.turn i p.1
  let k:=code a (copies tag) live (i,p.2)
  change (ordered tag c m)[k.val]?=some e at hit
  obtain ⟨small,read⟩:=List.getElem?_eq_some_iff.mp hit
  have in_:e∈ordered tag c m:=read ▸ List.getElem_mem small
  have match_:= (member_ tag c m e).mp in_
  have ordinal:(ordered tag c m).idxOf e=k.val:=by rw [←read];exact List.idxOf_getElem (unique tag c m) k.val small
  have rank:orderRank tag m e=k:=by apply Fin.ext;change (ordered tag (tag e) m).idxOf e=_;rw [match_,ordinal]
  unfold place;rw [rank]
  change (name tag (SourceSeats.turn ((code a (copies tag) live).symm ((code a (copies tag) live) (i,p.2))).1 (tag e))
    ((code a (copies tag) live).symm ((code a (copies tag) live) (i,p.2))).2,
    ((code a (copies tag) live).symm ((code a (copies tag) live) (i,p.2))).1)=_
  rw [Equiv.symm_apply_apply,match_];simp only [c,turn_turn]
theorem all_ends (many:∀c,2*copies tag≤firstCount tag c m) (p:Fin (packets tag)) (b:Bool):
    ∃e:Fin E,place tag m live e=(p,extreme a b) ∧ m e=true:=by
  obtain ⟨e,hit,_,mark⟩:=endpoints tag m live many (unname tag p) b
  have id_:name tag (unname tag p).1 (unname tag p).2=p:=by
    unfold name unname;simp only [Equiv.apply_symm_apply];exact finProdFinEquiv.apply_symm_apply p
  exact ⟨e,(located tag m live _ _ hit).trans (congrArg (fun k=>(k,extreme a b)) id_),mark⟩
theorem marked_ends (many:∀c,2*copies tag≤firstCount tag c m) (e:Fin E) (b:Bool)
    (end_:(place tag m live e).2=extreme a b):m e=true:=by
  obtain ⟨f,hit,mf⟩:=all_ends tag m live many (place tag m live e).1 b
  have eq_:=place_injective tag m live (hit.trans (Prod.ext rfl end_.symm));exact eq_ ▸ mf
end Paper7.FourCloneMoment.Seats
#print axioms Paper7.FourCloneMoment.Seats.all_ends
#print axioms Paper7.FourCloneMoment.Seats.marked_ends
