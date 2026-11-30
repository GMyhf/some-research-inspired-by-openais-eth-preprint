import Paper7.NativeDfsExtensionCounter

/-! A yielded geometric address suspends the actual cursor and sum. A genuine
chosen-order unit initializes the 64-group product. -/
noncomputable section
namespace Paper7.NativeDfsExtension.Physical
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsActive
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def visitElement (p : BinaryProfile) (v : Visit) := Element p.toProfile v.w
section Record
attribute [local irreducible] visitElement
structure Cursor where
  field : BinaryProfile
  v : Visit
  pos : 0<v.w
  index : ℕ
  sum : visitElement field v
  continuation : Files.Word
end Record
abbrev Cursor.use (r : Cursor) : Use := ⟨r.field,r.v.w,r.pos⟩
abbrev Cursor.c (r : Cursor) := NativeDfsBudget.Masked.Runtime.Cursor.Visit.mk r.v.point.bank r.index
def Cursor.dims (r : Cursor) := r.v.q.rootDims
def Cursor.acc (r : Cursor) := Leaf.block r.use r.sum
def Cursor.tail (r : Cursor) := Files.pair r.dims r.continuation
def Cursor.payload (r : Cursor) (resume : Files.Word) := Files.pair r.v.file (Files.pair resume (Files.pair r.acc r.tail))
def Cursor.source (r : Cursor) := Files.pair r.field.bytes (r.payload r.c.source)
def Cursor.pending (r : Cursor) := Files.pair r.v.file (Files.pair (CircuitLanguages.Fields.bits r.c.resume) (Files.pair r.acc r.continuation))
def Cursor.group (r : Cursor) := Files.pair (Files.pair r.v.file r.c.words)
  (Files.pair (Leaf.block r.use 1) (Files.pair r.dims r.pending))
def Cursor.event (r : Cursor) : Event :=
  if r.c.halt then goto r.field .probeDone (Files.pair r.acc r.tail)
  else if r.c.yielded then goto r.field .group r.group
  else goto r.field .cursor (r.payload (Fields.bits r.c.resume))
attribute [local irreducible] Prints NodePoint.bank NativeDfsBudget.Masked.Runtime.Cursor.Frame.bytes NativeDfsBudget.Masked.Runtime.Cursor.Frame.after
theorem Cursor.action : Prints Cursor.source (Event.code ∘ Cursor.event) := by
  have mod_ := (copy Cursor.source).first
  have src := (copy Cursor.source).second
  have physical:=src.second.first.then_ (NativeDfsBudget.Masked.Runtime.Cursor.ordinary.reindex Cursor.c)
  let tail:=fun r:Cursor=>Files.pair (Fields.bits r.c.resume) r.c.words
  let flagged:=fun r:Cursor=>r.c.yielded::tail r
  have stop_:Prints Cursor.source (fun r=>[r.c.halt]):=
    physical.then_ (NativeDfsLeaf.MaskFile.takeBit (fun r:Cursor=>r.c.halt) flagged)
  have flags:=physical.then_ (dropOne (fun r:Cursor=>r.c.halt) flagged)
  have emit_:Prints Cursor.source (fun r=>[r.c.yielded]):=flags.then_ (NativeDfsLeaf.MaskFile.takeBit (fun r:Cursor=>r.c.yielded) tail)
  have next:=flags.then_ (dropOne (fun r:Cursor=>r.c.yielded) tail)
  have finish:=advance .probeDone (mod_.both src.second.second)
  have skip_:=advance .cursor (mod_.both (src.first.both (next.first.both src.second.second)))
  have saved:Prints Cursor.source Cursor.pending:=
    src.first.both (next.first.both (src.second.second.first.both src.second.second.second.second))
  have width:=src.first.first.first.then_ ((NodePoint.field 7).reindex (fun r:Cursor=>r.v.point))
  have hdr:Prints Cursor.source (Use.source ∘ Cursor.use):=width.both mod_
  have one:=hdr.then_ ((Leaf.constant_register true).reindex Cursor.use)
  have start:Prints Cursor.source Cursor.group:=
    (src.first.both next.second).both (one.both (src.second.second.second.first.both saved))
  have begin_:=advance .group (mod_.both start)
  have branch:=NativeDfsLeaf.MaskFile.choose stop_ finish (NativeDfsLeaf.MaskFile.choose emit_ begin_ skip_)
  apply branch.congr
  intro r;cases h:r.c.halt <;>cases j:r.c.yielded <;>simp only [Function.comp_apply,Cursor.event,h,j,Bool.false_eq_true,if_false,if_true,Cursor.payload,goto]
end Paper7.NativeDfsExtension.Physical
