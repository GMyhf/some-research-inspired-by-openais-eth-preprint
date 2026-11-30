import Paper7.OrdinaryMenuSplitFiles
import Paper7.OrdinaryMenuBaseWires

/-! A public wire coordinate starts with the ordinary CNF and one
mixed-radix seat number. It is routed to one of the old physical incidences,
an appended baseline unit, or a real paired signed marker. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles
open SourceSeats SourceFormula SourceFilling SourceHost NativeDfsControl NativeDfsControl.Files
open NativeValueOracle WordClass.Physical MainUniform.Numbers
open scoped Classical
attribute [local irreducible] Prints Computes
structure Layout where
  p:Formula
  pos:0<ar p
  room:∀i j,adjust (originalLoad p i j)≤baseHeight p
namespace Layout
abbrev a(q:Layout):=ar q.p
abbrev b(q:Layout):=chunks q.p
abbrev h(q:Layout):=blocks q.p
def src(q:Layout):=source q.p
def places_(q:Layout):=seats q.a 64 (2*q.b)
def M(q:Layout):=q.places_.n
def «variables»(q:Layout):=(Order.fin q.p.n).sum (Order.fin q.p.m)
def fresh(q:Layout):=(fill q.p).fresh
def marked(q:Layout):=(unitNames q.a q.h).n
def baseV(q:Layout):=s0 q.p+q.fresh*2
def baseC(q:Layout):=length_ q.p+q.fresh
def variables_(q:Layout):=q.baseV+q.marked*2
def clauses_(q:Layout):=q.baseC+q.marked
theorem cells:Num src M:=by
  let a:=label_file.reindex Layout.p;let n:=length_file.reindex Layout.p;let b:=quarter_file.reindex Layout.p
  exact Capped.totalize (mul (mul (mul a.computes a.computes) (mul (mul (const src 2) b.computes) (const src 4))) n.computes)
theorem added:Num src fresh:=(fill_raw.then_ (FillFiles.Data.raw_size.reindex fill)).reindex Layout.p
theorem markers:Num src marked:=by
  let z:=label_file.reindex Layout.p;let L:=length_file.reindex Layout.p
  let h:=batches_file.reindex Layout.p
  exact Capped.totalize (mul (mul (mul z.computes z.computes) h.computes) (mul L.computes (mul L.computes L.computes)))
theorem base_vertices:Num src baseV:=Capped.totalize (plus (old_size.reindex Layout.p).computes (mul added.computes (const src 2)))
theorem base_clauses:Num src baseC:=Capped.totalize (plus (occurrences.reindex Layout.p).computes added.computes)
theorem vertices:Num src variables_:=Capped.totalize (plus base_vertices.computes (mul markers.computes (const src 2)))
theorem clauses:Num src clauses_:=Capped.totalize (plus base_clauses.computes markers.computes)

abbrev Site:=At M
def site:=indexed src M
def entry(q:Site):SeatFiles.Split:=⟨q.1.a,q.1.h,q.1.pos,q.1.places_.name q.2⟩
theorem numeric(q:Site):(entry q).ent.ord=q.2:=(q.1.places_.name).symm_apply_apply _
theorem unpack:Prints site (SeatFiles.Split.raw∘entry):=by
  let f:=copy site;let original:=fun q:Site=>q.1.p
  let lhs:=fun (t:Formula→ℕ) (go:Num source t)=>f.first.then_ (go.reindex original)
  let a:=lhs _ dim_;let b:=lhs _ quarter_file;let h:=lhs _ batches_file
  let w:=lhs _ label_file;let l:=lhs _ length_file
  let db:=Capped.totalize (mul (const site 2) b.computes)
  have ordinal:Num site (fun q=>(entry q).ent.ord.val):=f.second.congr (fun q=>congrArg (fun z=>tally z.val) (numeric q).symm)
  exact ((((a.both db).both (w.both l)).both ordinal).both (b.both h))
def basic(q:Site):=(entry q).basic
theorem unmarked:Flag site basic:=unpack.then_ (SeatFiles.Split.test.reindex entry)
abbrev Old:={q:Site//basic q=true}
abbrev New:={q:Site//basic q=false}
def orig(q:Old):SeatFiles.Split.Old:=⟨entry q.val,q.property⟩
def mark(q:New):SeatFiles.Split.New:=⟨entry q.val,q.property⟩
def baseSlot(q:Old):BaseSlot:=⟨q.val.1.p,q.val.1.room,(SeatFiles.Split.oldEnt (orig q)).z⟩
theorem baseline:Num (site∘(Subtype.val:Old→Site)) (fun q=>(baseSlot q).rawID.val):=by
  let f:=copy site;let raw:=fun x:Old=>x.val
  have ix:Num (site∘raw) (fun q=>(baseSlot q).addr.ord.val):=
    (unpack.reindex raw).then_ (SeatFiles.Split.oldOrdinal.reindex orig)
  exact ((f.first.reindex raw).both ix).then_ (BaseSlot.wire.reindex baseSlot)
theorem marker:Num (site∘(Subtype.val:New→Site)) (fun q=>SeatFiles.Split.name_ (mark q)):=
  (unpack.reindex Subtype.val).then_ (SeatFiles.Split.column.reindex mark)
theorem marked_bit:Flag (site∘(Subtype.val:New→Site)) (fun q=>(SeatFiles.Split.markedPort (mark q)).2):=
  (unpack.reindex Subtype.val).then_ (SeatFiles.Split.component_side.reindex mark)
end Layout
end Paper7.OrdinaryMenuPublic.LiteralFiles
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.baseline
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.marker
