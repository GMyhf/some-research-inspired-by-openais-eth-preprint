import Paper7.OrdinaryMenuVertexCodes
import Paper7.OrdinaryMenuBoundaryTables
import Paper7.OrdinaryMenuSpinPredicates

/-! Parse the original row tag and compute the three predicates needed
to write a complete table entry of the positive-only layout. Every
literal sign is fetched from the public physical half-wire. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.Tables
open LiteralFiles LiteralFiles.Layout NativePhysicalSlots OrdinaryMenuProbe
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open scoped Classical
attribute [local irreducible] Prints Computes

abbrev Seen (b : Bool) := Site b×Files.Word
abbrev spinSrc (b : Bool) := Vertex.spinSrc (src b)
def width {b : Bool} (p : Seen b) := count p.1
abbrev Visit (b : Bool) := At (width (b:=b))
abbrev ask (b : Bool) := indexed (spinSrc b) width
def realPort {b : Bool} (p : Visit b) : Port := ⟨p.1.1.1,physical (hit b p.1.1) p.2⟩
theorem dimension (b : Bool) : Num (spinSrc b) width :=
  (copy (spinSrc b)).first.then_ ((PortProgram.length_ Physical.raw obj widths.2.2 incidence b).reindex Prod.fst)
theorem every_file (b c : Bool) : Flag (spinSrc b) (fun p=>decide (every p.1 p.2 c)) :=
by
  apply (SpinPredicates.every width Prod.snd (dimension b) (copy (spinSrc b)).second c).congr
  intro p
  exact congrArg (fun z:Bool=>[z]) (decide_eq_decide.mpr Iff.rfl)
theorem signed_wire : Flag (ask true) (fun p:Visit true=>Endpoints.bit p.1.1.1.p
    (p.1.1.1.obj.edges (realPort p).2)) := by
  let select_ (p:Visit true) : PortProgram.Local obj true:=⟨p.1.1,p.2⟩
  let rd:=copy (ask true)
  have local_ : Prints (ask true) (PortProgram.localSrc Physical.raw obj true∘select_) :=
    rd.first.first.both rd.second
  have number := local_.then_ ((PortProgram.number Physical.raw obj widths.2.2 incidence true).reindex select_)
  have req : Prints (ask true) (port∘realPort) := rd.first.first.first.both number
  exact req.then_ (signs.reindex realPort)
theorem some_file : Flag (spinSrc true) (fun p=>decide (some_ p.1 p.2)) := by
  let read_:=copy (ask true)
  have val_ : Flag (ask true) (fun p:Visit true=>SlotSpins.spin p.1.2 p.2.val) := at_bit read_.first.second read_.second
  let test:=fun (p:Seen true) (j:Fin (width p))=>decide (SlotSpins.spin p.2 j.val=
    Endpoints.bit p.1.1.p (p.1.1.obj.edges (realPort ⟨p,j⟩).2))
  apply (SpinPredicates.some_ width test (dimension true) (SpinPredicates.compare val_ signed_wire)).congr
  intro p
  apply congrArg (fun b:Bool=>[b])
  apply decide_eq_decide.mpr
  simp only [test,decide_eq_true_eq]
  rfl

theorem copy_flag : Flag (src true) (fun p=>decide (tag p=.copy)) := by
  let f:=fun v:Site true=>v.1.p
  let rd:=copy (src true)
  let n:=rd.first.first.then_ (n_.reindex f)
  apply (Capped.totalize (lt_ rd.second.computes n.computes)).congr
  intro p
  change _=[decide (tag p=Kind.copy)]
  rw [public_tag]
  exact copyCode _ _ _
theorem clause_flag : Flag (src true) (fun p=>decide (tag p=.clause)) := by
  let f:=fun v:Site true=>v.1.p
  let rd:=copy (src true)
  let n:=rd.first.first.then_ (n_.reindex f)
  let original:=rd.first.first.then_ (old_size.reindex f)
  let d:=minus rd.second.computes original.computes
  let odd_:=Capped.totalize (equals (rem_ d (const (src true) 2) (fun _=>by decide)) (const (src true) 1))
  let after_:=NativeDfsLeaf.MaskFile.choose (Capped.totalize (lt_ rd.second.computes original.computes))
    (constant (src true) [true]) odd_
  apply (NativeDfsLeaf.MaskFile.choose (Capped.totalize (lt_ rd.second.computes n.computes))
    (constant (src true) [false]) after_).congr
  intro p
  change _=[decide (tag p=Kind.clause)]
  rw [public_tag]
  exact clauseCode _ _ _

end Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.Tables
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.Tables.signed_wire
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.Tables.some_file
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.Tables.clause_flag
