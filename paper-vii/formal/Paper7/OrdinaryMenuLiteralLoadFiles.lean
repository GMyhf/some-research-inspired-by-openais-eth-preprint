import Paper7.OrdinaryMenuLiteralLayout
import Paper7.NativeValueChoiceBudgets

/-! Read the winning vertex word from the actual graph image and count all
old wires in one specified class. Coordinates are represented by their
base-64 ordinals. Odd rows and their pairing can then be found by the same
public prefix-count/select operation used for the literal file. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open NativePhysicalSlots.Packing NativeGraphLabels NativeGraphTrial CircuitEncoding.Code CNFCloning
open scoped Classical BigOperators
attribute [local irreducible] Prints Computes

abbrev Vertex:=At (fun p:Formula=>(old p).count)
def vertex:=indexed source (fun p:Formula=>(old p).count)
def side (q:Vertex):LabelFiles.Graph.Site:=⟨old q.1,q.2⟩
theorem vertexWord:Num vertex (fun q:Vertex=>(old q.1).tag q.2):=
  (((copy vertex).first.then_ (chooser.reindex Sigma.fst)).both (copy vertex).second).then_ (LabelFiles.Graph.numeric.reindex side)
def first (q:End):Fin (old q.1).count:=(left q.1 q.2).castAdd _
def second_ (q:End):Fin (old q.1).count:=Fin.natAdd _ (right q.1 q.2)
def tagL (p:Formula)(e:Fin (M0 p)):=finFunctionFinEquiv (rows p (SourceFormula.sideOwner p.F (wire p e)))
def tagR (p:Formula)(e:Fin (M0 p)):=finFunctionFinEquiv (cols p (wire p e).1)
theorem tag_left(q:End):(old q.1).tag (first q)=(tagL q.1 q.2).val:=by
  change history (left q.1) (right q.1) (ar q.1) (left q.1 q.2).val=_
  unfold tagL rows finalWord;rw [key_left];exact (numeric_code _ (history_fits (left q.1) (right q.1) _)).symm
theorem tag_right(q:End):(old q.1).tag (second_ q)=(tagR q.1 q.2).val:=by
  change history (left q.1) (right q.1) (ar q.1) (s0 q.1+(right q.1 q.2).val)=_
  unfold tagR cols finalWord;rw [key_right];exact (numeric_code _ (history_fits (left q.1) (right q.1) _)).symm
theorem leftWord:Num half (fun q:End=>(tagL q.1 q.2).val):=by
  let visit(q:End):Vertex:=⟨q.1,first q⟩
  exact (((copy half).first.both leftName).then_ (vertexWord.reindex visit)).congr (fun q=>congrArg Files.tally (tag_left q))
theorem rightWord:Num half (fun q:End=>(tagR q.1 q.2).val):=by
  let visit(q:End):Vertex:=⟨q.1,second_ q⟩
  let base:Num half (fun q:End=>s0 q.1):=(copy half).first.then_ (old_size.reindex Sigma.fst)
  exact (((copy half).first.both (Capped.totalize (plus base.computes rightName.computes))).then_ (vertexWord.reindex visit)).congr
    (fun q=>congrArg Files.tally (tag_right q))
abbrev Site:=(p:Formula)×(Fin (W (ar p))×Fin (W (ar p)))
def loc (q:Site):Files.Word:=pair (source q.1) (pair (Files.tally q.2.1.val) (Files.tally q.2.2.val))
def cells_ (q:Site) (e:Fin (M0 q.1)):Bool:=decide (tagL q.1 e=q.2.1 ∧ tagR q.1 e=q.2.2)
abbrev Item:=At (fun q:Site=>M0 q.1)
def items:=indexed loc (fun q:Site=>M0 q.1)
def edge_(z:Item):End:=⟨z.1.1,z.2⟩
theorem yes:Flag items (fun q:Item=>cells_ q.1 q.2):=by
  let b:=copy items
  let source_:Prints items (fun q:Item=>half (edge_ q)):=b.first.first.both b.second
  have L:=source_.then_ (leftWord.reindex edge_)
  have R:=source_.then_ (rightWord.reindex edge_)
  apply (ChoiceGrid.and_ (Capped.totalize (equals L.computes b.first.second.first.computes))
    (Capped.totalize (equals R.computes b.first.second.second.computes))).congr
  intro q;apply congrArg (fun x:Bool=>[x]);simp [cells_,edge_,Fin.ext_iff]
theorem mask_file:Prints loc (fun q=>List.ofFn (cells_ q)):=
  vector loc (fun q:Site=>M0 q.1) cells_ ((copy loc).first.then_ (wires_.reindex Sigma.fst)) yes

def number(q:Site):ℕ:=originalLoad q.1 ((Order.digits (ar q.1) 64).name q.2.1) ((Order.digits (ar q.1) 64).name q.2.2)
theorem load_slots(q:Site):number q=(NativePhysicalSlots.slots (cells_ q)).length:=by
  rw [number,counted];apply congrArg (fun m=> (NativePhysicalSlots.slots m).length);funext e
  apply Bool.eq_iff_iff.mpr
  simp only [cells_,classMask,decide_eq_true_eq,Prod.ext_iff]
  apply and_congr
  · exact (Equiv.apply_eq_iff_eq_symm_apply finFunctionFinEquiv).symm
  · exact (Equiv.apply_eq_iff_eq_symm_apply finFunctionFinEquiv).symm
theorem load_file:Num loc number:=(MaskFiles.cardinal cells_ ((copy loc).first.then_ (wires_.reindex Sigma.fst)) mask_file).congr
  (fun q=>congrArg Files.tally (load_slots q).symm)
end Paper7.OrdinaryMenuPublic.LiteralFiles
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.leftWord
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.load_file
