import Paper7.OrdinaryMenuSplitNames

/-! The same original seat is decoded by an ordinary file program.
Only the realized branch is called. A marked branch supplies the actual
batch, edge/column index and row sign for that same wire. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.SeatFiles.Split
open SourceSeats MarkerBatch MarkerHost NativeDfsControl NativeDfsControl.Files
open NativeValueOracle WordClass.Physical MainUniform.Numbers
open scoped Classical
attribute [local irreducible] Prints Computes
def basic(p:Split):Bool:=decide (p.ent.block<p.copies_)
theorem test:Flag raw basic:=by
  let f:=copy raw
  exact Capped.totalize (lt_ (f.first.then_ (Entry.blockNum.reindex ent)).computes
    (mul (const raw 4) f.second.first.computes))
abbrev Old:={p:Split//basic p=true}
abbrev New:={p:Split//basic p=false}
def oldCopy(p:Old):Copies p.val.b:=
  (p.val.parts).getLeft (by
    cases e:p.val.parts with
    | inl v=>simp
    | inr v=>exfalso;have pri: p.val.ent.block<p.val.copies_:=of_decide_eq_true p.property
             have h:=(marked e).1;omega)
def batch(p:New):Fin p.val.h×Batch p.val.a:=
  (p.val.parts).getRight (by
    cases e:p.val.parts with
    | inr v=>simp
    | inl v=>exfalso;exact (of_decide_eq_false p.property) (unmarked e).1)
theorem old_eq(p:Old):p.val.parts=.inl (oldCopy p):=(Sum.inl_getLeft ..).symm
theorem new_eq(p:New):p.val.parts=.inr (batch p):=(Sum.inr_getRight ..).symm
def oldEnt(p:Old):Entry:=⟨p.val.a,p.val.b,((p.val.z.1.1,oldCopy p),p.val.z.2)⟩
def flags(p:New):MarkerFiles.Input:=⟨p.val.a,p.val.z.2,(batch p).2.1,(batch p).2.2⟩
def sourceO:=raw∘(Subtype.val:Old→Split)
def sourceN:=raw∘(Subtype.val:New→Split)
theorem oldOrdinal:Num sourceO (fun p=>(oldEnt p).ord.val):=by
  let f:=copy sourceO
  let z:=fun x:Old=>x.val.ent
  let len:=f.first.then_ (Entry.fields_.2.2.2.reindex z)
  let slot:=f.first.then_ (Entry.slot.reindex z)
  let blk:=f.first.then_ (Entry.blockNum.reindex z)
  let side:=f.first.then_ (Entry.cellNum.reindex z)
  let size_:=mul (const sourceO 4) f.second.first.computes
  apply (Capped.totalize (plus slot.computes (mul len.computes (plus blk.computes (mul size_ side.computes))))).congr
  intro p;exact congrArg tally (unmarked (old_eq p)).2.symm
def hIndex(p:New):=(batch p).1.val
def bIndex(p:New):=((batches p.val.a).name.symm (batch p).2).val
theorem ordinals:Num sourceN hIndex ∧ Num sourceN bIndex:=by
  let f:=copy sourceN;let z:=fun p:New=>p.val.ent
  let L:=f.first.then_ (Entry.fields_.2.2.2.reindex z)
  let b:=f.first.then_ (Entry.blockNum.reindex z)
  let rest:=minus b.computes (mul (const sourceN 4) f.second.first.computes)
  have cap:Num sourceN (fun p=>p.val.width):=Capped.totalize (mul L.computes (mul (const sourceN 2) L.computes))
  have pos(p:New):0<p.val.width:=Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
  exact ⟨(Capped.totalize (quot rest cap.computes pos)).congr (fun p=>congrArg tally (marked (new_eq p)).2.1),
    (Capped.totalize (rem_ rest cap.computes pos)).congr (fun p=>congrArg tally (marked (new_eq p)).2.2)⟩
theorem flag_data:Prints sourceN (MarkerFiles.Input.file∘flags):=by
  let f:=copy sourceN;let z:=fun p:New=>p.val.ent
  let a:=f.first.then_ (Entry.fields_.1.reindex z)
  let L:=f.first.then_ (Entry.fields_.2.2.2.reindex z)
  let slot:=f.first.then_ (Entry.slot.reindex z)
  let num:=ordinals.2
  let pos:=fun p:New=>Nat.two_pow_pos p.val.a
  have packet:=rem_ (quot num.computes L.computes pos) (const sourceN 2) (fun _=>by decide)
  have vec:=rem_ num.computes L.computes pos
  have selector:=quot num.computes (mul (const sourceN 2) L.computes) (fun p=>Nat.mul_pos (by decide) (pos p))
  have law(p:New):=batch_fields p.val (batch p).2.1 (batch p).2.2
  exact (a.both L).both (slot.both
    (((Capped.totalize selector).congr (fun p=>congrArg tally (law p).2.2)).both
    (((Capped.totalize packet).congr (fun p=>congrArg tally (law p).1)).both
    ((Capped.totalize vec).congr (fun p=>congrArg tally (law p).2.1)))))
def markedPort(p:New):=MarkerHost.port ((MarkedSeats.key p.val.a 64 p.val.h).symm (p.val.z.1.1,(batch p).1)) p.val.z.2 (batch p).2
def name_(p:New):=((unitNames p.val.a p.val.h).name.symm (markedPort p).1).val
theorem column:Num sourceN name_:=by
  let f:=copy sourceN;let z:=fun x:New=>x.val.ent
  let side:=f.first.then_ (Entry.cellNum.reindex z)
  let slot:=f.first.then_ (Entry.slot.reindex z)
  let L:=f.first.then_ (Entry.fields_.2.2.2.reindex z)
  let block:=plus ordinals.1.computes (mul f.second.second.computes side.computes)
  let s:=flag_data.then_ (MarkerFiles.Input.shared.reindex flags)
  let b:=flag_data.then_ (((copy MarkerFiles.Input.file).second.second.first).reindex flags)
  have result:=plus (plus (plus s.computes (mul L.computes b.computes))
    (mul (timesPower 2 L.computes) slot.computes)) (mul (timesPower 3 L.computes) block)
  exact (Capped.totalize result).congr (fun p=>congrArg tally (unit_id p.val (batch p).1 (batch p).2).symm)
theorem component_side:Flag sourceN (fun p=>(markedPort p).2):=flag_data.then_ (MarkerFiles.Input.endBit.reindex flags)
end Paper7.OrdinaryMenuPublic.SeatFiles.Split
#print axioms Paper7.OrdinaryMenuPublic.SeatFiles.Split.oldOrdinal
#print axioms Paper7.OrdinaryMenuPublic.SeatFiles.Split.column
