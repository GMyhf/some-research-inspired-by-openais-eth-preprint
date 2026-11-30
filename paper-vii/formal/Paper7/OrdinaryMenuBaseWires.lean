import Paper7.OrdinaryMenuWireLabels
import Paper7.OrdinaryMenuSeatNumbers

/-! The baseline wire in a specified class, copy and slot is the selected
physical edge of the source mask at the mixed-radix ordinal of that copy
and slot. The scan includes the original incidences and every added unit. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open SourceSeats SourceFilling SourceHost SourceFormula NativePhysicalSlots
open scoped Classical BigOperators
attribute [local irreducible] Prints Computes
structure BaseSlot where
  p:Formula
  room:∀i j,adjust (originalLoad p i j)≤baseHeight p
  z:Seat (ar p) 64 (chunks p)
namespace BaseSlot
abbrev T(q:BaseSlot):=SeatFiles.order (ar q.p) (chunks q.p)
def addr(q:BaseSlot):SeatFiles.Entry:=⟨ar q.p,chunks q.p,q.z⟩
def raw(q:BaseSlot):=pair (source q.p) (tally q.addr.ord.val)
def row(q:BaseSlot):=(cell q.z).1
def col(q:BaseSlot):=(cell q.z).2
def packed(q:BaseSlot):=base (sideOwner q.p.F) (rows q.p) (cols q.p) q.room (places q.p) q.z
def rawID(q:BaseSlot):=(baselineNames q.p).name.symm q.packed
def tags(q:BaseSlot):=key (b:=chunks q.p) (sideOwner q.p.F) (rows q.p) (cols q.p)
def mask_(q:BaseSlot)(j:Fin (baselineWidth q.p)):Bool:=decide (q.tags ((baselineNames q.p).name j)=cell q.z)
def fibre(q:BaseSlot):=(baselineNames q.p).restrict (fun e=>q.tags e=cell q.z)
def slotOrder(q:BaseSlot):=classSize (b:=chunks q.p) (cell q.z)
def same(q:BaseSlot):q.slotOrder.n=q.fibre.n:=
  (q.slotOrder.length_eq.trans ((class_size (cell q.z)).trans (fiber (sideOwner q.p.F) (rows q.p) (cols q.p) q.room (cell q.z)).symm)).trans q.fibre.length_eq.symm
def index(q:BaseSlot):Fin (slots q.mask_).length:=
  Fin.cast q.same (q.slotOrder.name.symm ⟨q.z,rfl⟩)
theorem index_value(q:BaseSlot):q.index.val=q.z.2.val+q.addr.L*q.addr.block:=rfl
theorem selected(q:BaseSlot):q.rawID=NativePhysicalSlots.physical q.mask_ q.index:=by
  have eq_:q.packed=(q.fibre.name q.index).val:=rfl
  change (baselineNames q.p).name.symm q.packed=_
  rw [eq_];exact (baselineNames q.p).name.symm_apply_apply _
theorem geometry:Prints raw (SeatFiles.Entry.source∘addr):=by
  let start:=copy raw;let f:=fun q:BaseSlot=>q.p
  have a:=start.first.then_ (dim_.reindex f)
  have b:=start.first.then_ (quarter_file.reindex f)
  have w:=start.first.then_ (label_file.reindex f)
  have l:=start.first.then_ (length_file.reindex f)
  exact ((a.both b).both (w.both l)).both start.second
abbrev Hit:=At (fun q:BaseSlot=>baselineWidth q.p)
def site:=indexed raw (fun q:BaseSlot=>baselineWidth q.p)
def ref_(z:Hit):BaseEdge:=⟨z.1.p,z.2⟩
private theorem digit_eq {a:ℕ} (x y:Fin a→Fin 64):
    (finFunctionFinEquiv x).val=(finFunctionFinEquiv y).val ↔ x=y:=
  ⟨fun eq_=>finFunctionFinEquiv.injective (Fin.ext eq_),fun eq_=>congrArg (fun j=> (finFunctionFinEquiv j).val) eq_⟩
theorem flag:Flag site (fun z:Hit=>z.1.mask_ z.2):=by
  let s:=copy site
  let bank:Prints site (baselineFile∘ref_):=s.first.first.both s.second
  let k:=fun v:Hit=>v.1.addr
  have geom:=s.first.then_ (geometry.reindex Sigma.fst)
  have left:=bank.then_ ((wire_labels false).reindex ref_)
  have right:=bank.then_ ((wire_labels true).reindex ref_)
  have l:=geom.then_ ((SeatFiles.Entry.oriented true).reindex k)
  have r:=geom.then_ ((SeatFiles.Entry.oriented false).reindex k)
  apply (ChoiceGrid.and_ (Capped.totalize (equals left.computes l.computes)) (Capped.totalize (equals right.computes r.computes))).congr
  intro z;apply congrArg (fun v:Bool=>[v])
  let actual:=z.1.tags ((baselineNames z.1.p).name z.2)
  let required:=cell z.1.z
  change (decide ((finFunctionFinEquiv actual.1).val=(finFunctionFinEquiv required.1).val) &&
    decide ((finFunctionFinEquiv actual.2).val=(finFunctionFinEquiv required.2).val))=decide (actual=required)
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,digit_eq,Prod.ext_iff]
theorem wire:Num raw (fun q=>q.rawID.val):=by
  have size_:=((copy raw).first.then_ (baseline_width.reindex BaseSlot.p))
  have marks:=vector raw (fun q:BaseSlot=>baselineWidth q.p) mask_ size_ flag
  have position:=geometry.then_ (SeatFiles.Entry.slot.reindex addr)
  have length:=geometry.then_ (SeatFiles.Entry.fields_.2.2.2.reindex addr)
  have copy_:=geometry.then_ (SeatFiles.Entry.blockNum.reindex addr)
  have rd:Num raw (fun q=>q.index.val):=
    (Capped.totalize (plus position.computes (mul length.computes copy_.computes))).congr
      (fun q=>congrArg tally q.index_value.symm)
  exact (MaskFiles.locate mask_ size_ marks index rd).congr (fun q=>congrArg (fun v=>tally v.val) q.selected.symm)
end BaseSlot
end Paper7.OrdinaryMenuPublic.LiteralFiles
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.BaseSlot.wire
