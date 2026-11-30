import Paper7.OrdinaryMenuScopeLogic
import Paper7.OrdinaryMenuWireSigns
import Paper7.GlobalParityLengthAdvice
import Paper7.OrdinaryMenuSpinPredicates

/-! The local assignment is a byte string presented to the vertex. Short
inputs are zero-extended, and only real incident ports are inspected.
Each literal comparison uses the signed original occurrence or unit. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native.Scopes
open SourceSeats SourceHost SourceFormula SourceFilling MarkerHost NativeDfsControl NativeDfsControl.Files
open NativeValueOracle WordClass.Physical MainUniform.Numbers NativePhysicalSlots OrdinaryMenuProbe
open scoped Classical
attribute [local irreducible] Prints Computes
abbrev Seen(b:Bool):=Sites b×Files.Word
abbrev row(b:Bool):=Vertex.spinSrc (s b)
def degree {b:Bool}(p:Seen b):=count p.1
abbrev Visit(b:Bool):=At (degree (b:=b))
def ask(b:Bool):=indexed (row b) degree
def portOf {b:Bool}(p:Visit b):Local b:=⟨p.1.1,p.2⟩
def wireOf(p:Visit true):Layout.Site:=⟨p.1.1.1.l,at_ (portOf p)⟩
theorem dimension(b:Bool):Num (row b) degree:=(copy (row b)).first.then_ ((counted b).reindex Prod.fst)
theorem read(b:Bool):Flag (ask b) (fun p:Visit b=>spin p.1.2 p.2.val):=
  at_bit (copy (ask b)).first.second (copy (ask b)).second
theorem raw_wire:Prints (ask true) (Layout.site∘wireOf):=by
  let f:=copy (ask true)
  have p:Prints (ask true) (localSource true∘portOf):=f.first.first.both f.second
  exact f.first.first.first.first.both (p.then_ ((slot true).reindex portOf))
theorem checked_sign:Flag (ask true) (fun p:Visit true=>p.1.1.1.l.sign (p.1.1.1.q.edges (at_ (portOf p)))):=by
  apply (raw_wire.then_ (WireSigns.physical.reindex wireOf)).congr
  intro p;apply congrArg (fun z:Bool=>[z]);change WireSigns.bit _ (actualWire (wireOf p))=sign _ (actualWire (wireOf p))
  rcases actualWire (wireOf p) with (a|b)|c <;>rfl
theorem invert {X:Type}{S:X→Files.Word}{f:X→Bool}(h:Flag S f):Flag S (fun x=>!(f x)):=by
  exact SpinPredicates.invert h
theorem compare {X:Type}{S:X→Files.Word}{f g:X→Bool}(x:Flag S f)(y:Flag S g):Flag S (fun p=>decide (f p=g p)):=by
  exact SpinPredicates.compare x y
theorem some (b:Bool)(test:(p:Seen b)→Fin (degree p)→Bool)
    (unit:Flag (ask b) (fun q:Visit b=>test q.1 q.2)):
    Flag (row b) (fun p=>decide (∃j,test p j=true)):=
  SpinPredicates.some_ degree test (dimension b) unit
theorem every_file (b c:Bool):Flag (row b) (fun p=>decide (every p.1 p.2 c)):=by
  let pred:=fun (p:Seen b)(j:Fin (degree p))=>decide (spin p.2 j.val=c)
  have yes:Flag (ask b) (fun q:Visit b=>pred q.1 q.2):=compare (read b) (constant (ask b) [c])
  apply (invert (some b (fun p j=>!(pred p j)) (invert yes))).congr;intro p;apply congrArg (fun z:Bool=>[z])
  apply Bool.eq_iff_iff.mpr
  simp [pred,every,degree]
theorem clause_file:Flag (row true) (fun p=>decide (yesLit p.1 p.2)):=by
  let test:=fun (p:Seen true)(j:Fin (degree p))=>decide (spin p.2 j.val=p.1.1.l.sign (p.1.1.q.edges (at_ (portOf ⟨p,j⟩))))
  apply (some true test (compare (read true) checked_sign)).congr;intro p;apply congrArg (fun z:Bool=>[z]);apply decide_eq_decide.mpr
  simp only [test,decide_eq_true_eq];rfl
end Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native.Scopes
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native.Scopes.every_file
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native.Scopes.clause_file
