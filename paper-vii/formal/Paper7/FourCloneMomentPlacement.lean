import Paper7.FourCloneMomentSeats
import Mathlib.Data.List.Nodup

/-! Invert the actual stable ordering inside every cell. This produces
a legal injective real-wire placement with the printed common number
of packet copies, associated ordered labels, and an occupied marked
wire at both extreme positions of every physical packet. -/
namespace Paper7.FourCloneMoment.Seats
open NativePhysicalSlots NativePhysicalSlots.Packing SourceSeats
open scoped BigOperators
variable {E a:ℕ} (tag:Fin E→Class a) (m:Fin E→Bool)
theorem ordered_length (c:Class a):(ordered tag c m).length=load tag c:=by
  let l:=slots (classMask tag c)
  have nodup:l.Nodup:=(List.nodup_finRange _).filter _
  have e: (ordered tag c m).Perm l:=List.perm_ext_iff_of_nodup (unique tag c m) nodup |>.mpr (fun x=>by
    rw [member_];change _ ↔ x∈slots _;rw [member];simp [classMask])
  exact e.length_eq
def orderRank (e:Fin E):Fin (2^a*copies tag):=
  let xs:=ordered tag (tag e) m
  ⟨xs.idxOf e,(List.idxOf_lt_length_iff.mpr ((member_ ..).mpr rfl)).trans_le
      ((ordered_length tag m _).le.trans ((fits tag _).trans_eq (Nat.mul_comm _ _)))⟩
def place (alive:0<a) (e:Fin E):Fin (packets tag)×Slot a:=
  let seat:=(code a (copies tag) alive).symm (orderRank tag m e)
  (name tag (SourceSeats.turn seat.1 (tag e)) seat.2,seat.1)
theorem placed_cell (alive:0<a) (e:Fin E):
    SourceSeats.turn (place tag m alive e).2 (unname tag (place tag m alive e).1).1=tag e:=by
  simp only [place,named,turn_turn]
theorem placed_read (alive:0<a) (e:Fin E):
    at_ tag m alive (unname tag (place tag m alive e).1) (place tag m alive e).2=some e:=by
  simp only [at_,place,named,turn_turn]
  change (ordered tag (tag e) m)[((code a (copies tag) alive) ((code a (copies tag) alive).symm (orderRank tag m e))).val]?=_
  rw [Equiv.apply_symm_apply];unfold orderRank;rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr ((member_ tag _ m e).mpr rfl))]
  exact congrArg some (List.getElem_idxOf _)
theorem place_injective (alive:0<a):Function.Injective (place tag m alive):=by
  intro e f same
  let decoder:(Fin (packets tag)×Slot a)→Option (Fin E):=fun z=>at_ tag m alive (unname tag z.1) z.2
  have eq_:=congrArg decoder same
  exact Option.some.inj ((placed_read tag m alive e).symm.trans (eq_.trans (placed_read tag m alive f)))
theorem symbols_exact (alive:0<a) (e:Fin E) (i:Fin a):
    rowTag (symbols (labels tag) i) i.val (place tag m alive e).1 (place tag m alive e).2=(tag e).1 i ∧
      colTag (symbols (labels tag) i) i.val (place tag m alive e).1 (place tag m alive e).2=(tag e).2 i:=by
  let pos:=place tag m alive e
  have v:=placed_cell tag m alive e
  apply And.intro
  · have eq_:=congrArg (fun c:Class a=>c.1 i) v
    cases h:ModeLabels.digit i.val pos.2.val <;>simpa [pos,turn,SourceSeats.turn,NativePhysicalSlots.symbols,rowTag,labels,h] using eq_
  · have eq_:=congrArg (fun c:Class a=>c.2 i) v
    cases h:ModeLabels.digit i.val pos.2.val <;>simpa [pos,turn,SourceSeats.turn,NativePhysicalSlots.symbols,colTag,labels,h] using eq_
end Paper7.FourCloneMoment.Seats
#print axioms Paper7.FourCloneMoment.Seats.place_injective
#print axioms Paper7.FourCloneMoment.Seats.symbols_exact
