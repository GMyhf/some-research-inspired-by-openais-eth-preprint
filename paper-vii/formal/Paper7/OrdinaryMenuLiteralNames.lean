import Paper7.OrdinaryMenuFilterFiles
import Paper7.NativeValueCNFRows
import Paper7.NativeValueProbeSlots
import Paper7.MainUniformSchedule
import Paper7.AlgebraSourceCNFGraph
/-! Physical occurrence names for arbitrary width-three indexed CNFs. The
published order scans the three possible positions of every real clause,
keeping exactly its actual literals. At an occupied ordinal the same
ordinary machine recovers the old variable number and its polarity. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open MainUniform.Numbers NativePhysicalSlots CircuitEncoding.Code CNFCloning SourceFormula
open scoped Classical
attribute [local irreducible] Prints Computes
abbrev Formula:=CNFPad.Job
def source(p:Formula):Files.Word:=pair (tally p.n) (CNFPad.raw p)
theorem n_:Num source (fun p=>p.n):=(copy source).first
theorem rows_:Num source (fun p=>p.m):=(copy source).second.then_ CNFPad.count_file
def scan(p:Formula):Order (Fin p.m×Fin 3):=(Order.fin p.m).prod (Order.fin 3)
def flag(p:Formula)(u:Fin p.m×Fin 3):Bool:=decide (u.2.val<p.F[u.1].length)
def mask(p:Formula):Fin (p.m*3)→Bool:=flag p∘(scan p).name
def places(p:Formula):Order (Position p.F):=
  let e:{v:Fin p.m×Fin 3//flag p v=true}≃Position p.F:=
    {toFun:=fun v=>⟨v.val.1,⟨v.val.2.val,of_decide_eq_true v.property⟩⟩
     invFun:=fun z=>⟨(z.1,⟨z.2.val,z.2.isLt.trans_le (p.three _ (List.getElem_mem ..))⟩),decide_eq_true z.2.isLt⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl}
  ⟨((scan p).select (flag p)).n,((scan p).select (flag p)).name.trans e⟩
def length_(p:Formula):ℕ:=(places p).n
def grid(p:Formula):ℕ:=p.m*3
abbrev Grid:=At grid
def gridFile:=indexed source grid
def ij(q:Grid):Fin q.1.m×Fin 3:=(scan q.1).name q.2
theorem grid_size:Num source grid:=Capped.totalize (mul rows_.computes (const source 3))
theorem scans:Num gridFile (fun q=>(ij q).1.val) ∧ Num gridFile (fun q=>(ij q).2.val):=by
  let p:Num gridFile (fun q=>q.2.val):=(copy gridFile).second
  exact ⟨Capped.totalize (quot p.computes (const gridFile 3) (fun _=>by decide)),
         Capped.totalize (rem_ p.computes (const gridFile 3) (fun _=>by decide))⟩
theorem bank:Prints source (fun p=>List.ofFn (mask p)):=by
  apply vector source grid mask grid_size
  have row:Prints gridFile (fun q=>CNFPad.source ⟨q.1,(ij q).1⟩):=(copy gridFile).first.second.both scans.1
  have len:=row.then_ (CNFPad.arity_file.reindex (fun q:Grid=>(⟨q.1,(ij q).1⟩:CNFPad.Row)))
  exact Capped.totalize (lt_ scans.2.computes len.computes)
theorem occurrences:Num source length_:=MaskFiles.cardinal mask grid_size bank
abbrev Pointer:=At length_
def original:=indexed source length_
def pos(q:Pointer):Position q.1.F:=(places q.1).name q.2
def physical(q:Pointer):Fin (grid q.1):=NativePhysicalSlots.physical (mask q.1) q.2
def lookup(q:Pointer):Grid:=⟨q.1,physical q⟩
theorem spot:Num original (fun q=>(physical q).val):=by
  let f:=copy original
  exact MaskFiles.locate (fun q:Pointer=>mask q.1)
    (f.first.then_ (grid_size.reindex Sigma.fst)) (f.first.then_ (bank.reindex Sigma.fst))
    (fun q=>q.2) f.second
theorem actualRow:Num original (fun q=>(pos q).1.val) ∧ Num original (fun q=>(pos q).2.val):=by
  have build:Prints original (fun q=>(gridFile (lookup q))):=(copy original).first.both spot
  exact ⟨build.then_ (scans.1.reindex lookup),build.then_ (scans.2.reindex lookup)⟩
def literal(q:Pointer):CNFPad.Lit:=⟨⟨q.1,(pos q).1⟩,(pos q).2⟩
theorem literal_file:Prints original (fun q=>CNFPad.literalSource (literal q)):=
  (((copy original).first.second.both actualRow.1).both actualRow.2)
theorem name:Num original (fun q=>(owner q.1.F (pos q)).val):=by
  let b:=fun q:Pointer=>field q.1.b (owner q.1.F (pos q)).val
  have bits:Prints original b:=literal_file.then_ (CNFPad.name_file.reindex literal)
  have size:Num original (fun q=>q.1.n):=(copy original).first.first
  have good(q:Pointer):BinaryIndex.value (b q)=(owner q.1.F (pos q)).val:=
    BinaryIndex.field_val _ _ ((owner q.1.F (pos q)).isLt.trans_le ((Nat.le_add_right q.1.n q.1.m).trans (CNFPad.old_range q.1).le))
  exact (CNFPad.bounded_number original b _ bits size (fun q=>(good q).trans_le (owner q.1.F (pos q)).isLt.le)).congr
    (fun q=>congrArg tally (good q))
theorem polarity:Flag original (fun q=>(literal q).value.2):=literal_file.then_ (CNFPad.sign_file.reindex literal)
end Paper7.OrdinaryMenuPublic.LiteralFiles
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.occurrences
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.name
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.polarity
