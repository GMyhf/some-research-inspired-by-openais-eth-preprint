import Paper7.OrdinaryMenuBoundaryMaskFiles

/-! The positive-only physical packing transducer. An input consists
of the original source CNF and one public packet-slot ordinal. Its
output is the actual source half-wire ordinal of that slot. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Literal.Slot
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open LiteralFiles SourceSeats SourceFormula NativePhysicalSlots
open scoped Classical
attribute [local irreducible] Prints Computes
abbrev Inside := At (fun q:Slot=>q.seats_.n)
def seatSite := indexed raw (fun q:Slot=>q.seats_.n)
theorem classSizeFile : Num raw (fun q=>q.seats_.n) :=
  (copy raw).first.then_ (Literal.height_file.reindex Slot.p)
def outside (e : Inside) : Prop :=
  e.2.val/e.1.geo.L%4=0 ∧ (e.2.val%e.1.geo.L=0 ∨ e.2.val%e.1.geo.L+1=e.1.geo.L)
theorem number_test (e : Inside) : e.1.seats_.name e.2∉Set.range e.1.pos ↔ ¬outside e := by
  rw [seat_available,extremeSeat,decide_eq_false_iff_not]
  rfl
theorem seat_flag : Flag seatSite (fun e:Inside=>e.1.seatMask e.2) := by
  let read := copy seatSite
  let len := read.first.then_ ((geometry.then_ (SeatFiles.Entry.fields_.2.2.2.reindex Slot.geo)).reindex Sigma.fst)
  have positive (e:Inside) : 0<e.1.geo.L := Nat.two_pow_pos _
  let slot := Capped.totalize (rem_ read.second.computes len.computes positive)
  let block := Capped.totalize (quot read.second.computes len.computes positive)
  let quad := Capped.totalize (rem_ block.computes (const seatSite 4) (fun _=>by decide))
  have zero := Capped.totalize (equals quad.computes (const seatSite 0))
  have first := Capped.totalize (equals slot.computes (const seatSite 0))
  have last := Capped.totalize (equals slot.successor.computes len.computes)
  have ends : Flag seatSite (fun e:Inside=>
      decide (e.2.val%e.1.geo.L=0 ∨ e.2.val%e.1.geo.L+1=e.1.geo.L)):=by
    apply (NativeDfsLeaf.MaskFile.choose first (constant seatSite [true]) last).congr
    intro e
    by_cases low:e.2.val%e.1.geo.L=0 <;>simp [low]
  have discard : Flag seatSite (fun e:Inside=>decide (outside e)) := by
    apply (ChoiceGrid.and_ zero ends).congr
    intro e
    apply congrArg (fun b:Bool=>[b])
    apply Bool.eq_iff_iff.mpr
    simp only [outside,Bool.and_eq_true,decide_eq_true_eq]
  apply (NativeDfsLeaf.MaskFile.choose discard (constant seatSite [false]) (constant seatSite [true])).congr
  intro e
  change (if decide (outside e) then [false] else [true])=[decide (e.1.seats_.name e.2∉Set.range e.1.pos)]
  by_cases fromBound:outside e
  · simp only [decide_eq_true fromBound,if_true,decide_eq_false (fun a=>(number_test e).mp a fromBound)]
  · simp only [decide_eq_false fromBound,Bool.false_eq_true,if_false,decide_eq_true ((number_test e).mpr fromBound)]
theorem seat_bank : Prints raw (fun q=>List.ofFn q.seatMask) :=
  vector raw (fun q=>q.seats_.n) seatMask classSizeFile seat_flag
theorem base_index : Num raw (fun q=>q.baseIndex.val) := by
  let pos := geometry.then_ (SeatFiles.Entry.slot.reindex Slot.geo)
  let len := geometry.then_ (SeatFiles.Entry.fields_.2.2.2.reindex Slot.geo)
  let blk := geometry.then_ (SeatFiles.Entry.blockNum.reindex Slot.geo)
  exact (Capped.totalize (plus pos.computes (mul len.computes blk.computes))).congr
    (fun q=>congrArg tally q.base_value.symm)

set_option maxHeartbeats 1000000 in
theorem wire : Num raw (fun q=>q.rawID.val) := by
  have test := geometry.then_ (EntryFiles.selected.reindex Slot.geo)
  apply chooseOn raw _ (fun q=>extremeSeat q.z) test
  · let I := {q:Slot//extremeSeat q.z=true}
    let src := raw∘(Subtype.val:I→Slot)
    let idx (q:I) : Fin (slots q.val.hitsMarked).length := ⟨0,q.val.marked_first⟩
    have raw_ := MaskFiles.locate (fun q:I=>q.val.hitsMarked) (wireWidth.reindex Subtype.val)
      (marked_bank.reindex Subtype.val) idx (Capped.totalize (const src 0))
    exact raw_.congr (fun q=>congrArg (fun i=>tally i.val) (q.val.find_marked q.property).symm)
  · let I := {q:Slot//extremeSeat q.z=false}
    let nr (q:I) := q.val.seatOrdinal q.property
    have prefix_ := MaskFiles.address (fun q:I=>q.val.seatMask) (classSizeFile.reindex Subtype.val)
      (seat_bank.reindex Subtype.val) (fun q=>q.val.baseIndex) (fun q=>q.val.free_seat q.property)
      (base_index.reindex Subtype.val)
    have index : Num (raw∘Subtype.val) (fun q:I=>(nr q).val) :=
      prefix_.congr (fun q=>congrArg (fun i=>tally i.val) (q.val.actual_rank q.property).symm)
    have classEntry := MaskFiles.locate (fun q:I=>q.val.gapMask) (classWidth.reindex Subtype.val)
      (gap_bank.reindex Subtype.val) (fun q=>q.val.gapOrdinal q.property) index
    have pick := MaskFiles.locate (fun q:I=>q.val.hostMask) (wireWidth.reindex Subtype.val)
      (hostBank.reindex Subtype.val) (fun q=>q.val.classOrdinal q.property) classEntry
    exact pick.congr (fun q=>congrArg (fun i=>tally i.val) (q.val.find_gap q.property).symm)

end Paper7.OrdinaryMenuPublic.Boundary.Literal.Slot
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Slot.seat_flag
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Slot.wire
