import Paper7.OrdinaryMenuWireHeight

/-! Read an arbitrary baseline edge in its real source order, including
both polarities of a parity-correction component. Its two labels are
computed from the physical formula alone. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open SourceSeats SourceFilling SourceHost SourceFormula
open scoped Classical BigOperators
attribute [local irreducible] Prints Computes
def baselineNames(p:Formula):=wires (b:=chunks p) (sideOwner p.F) (rows p) (cols p) (places p)
def baselineWidth(p:Formula):=(baselineNames p).n
abbrev BaseEdge:=At baselineWidth
def baselineFile:=indexed source baselineWidth
def writtenLabel (which:Bool)(z:BaseEdge):Fin (fill z.1).n:=
  let k:=key (b:=chunks z.1) (sideOwner z.1.F) (rows z.1) (cols z.1) ((baselineNames z.1).name z.2)
  if which then finFunctionFinEquiv k.2 else finFunctionFinEquiv k.1
theorem baseline_width:Num source baselineWidth:=WireHeight.width_file chunks height_file
def oldKey(b:Bool)(z:End):Fin (fill z.1).n:=if b then tagR z.1 z.2 else tagL z.1 z.2
theorem old_key(b:Bool):Num half (fun z=>(oldKey b z).val):=WireHeight.old_key b
def freshTotal(p:Formula):=(fill p).fresh*2
def freshWord (p:Formula)(j:Fin (freshTotal p)):=finProdFinEquiv.symm j
theorem old_edge(b:Bool)(p:Formula)(j:Fin (M0 p)):
    writtenLabel b ⟨p,j.castAdd (freshTotal p)⟩=oldKey b ⟨p,j⟩:=WireHeight.old_edge chunks b p j
theorem fresh_edge(b:Bool)(p:Formula)(j:Fin (freshTotal p)):
    writtenLabel b ⟨p,Fin.natAdd (M0 p) j⟩=
      FillFiles.Data.unitLabel b (finTwoEquiv (freshWord p j).2) ⟨fill p,(freshWord p j).1⟩:=
  WireHeight.fresh_edge chunks b p j
theorem wire_labels(b:Bool):Num baselineFile (fun z=>(writtenLabel b z).val):=
  WireHeight.labels chunks height_file b
end Paper7.OrdinaryMenuPublic.LiteralFiles
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.wire_labels
