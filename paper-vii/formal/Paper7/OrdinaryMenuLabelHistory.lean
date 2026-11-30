import Paper7.NativeGraphLayoutBank
import Paper7.NativeDfsOwnershipRead
import Paper7.WordClassPhysicalLists
import Paper7.MainUniformLabelSampling
import Paper7.NativeDfsRawFiles
import Paper7.NativeValueProbeSlots
import Paper7.NativePublicNumberFiles

/-! The graph-only conditional-expectation chooser is run on the compact
original endpoints. A requested vertex label is recovered from its genuine
winning row, including when that vertex is isolated. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LabelFiles
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open NativeGraphLabels NativeGraphMeasure NativeGraphTrial NativeGraphProgram NativeGraphTable
open NativePhysicalSlots.Packing NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators
attribute [local irreducible] Prints Computes

structure Graph where
  E:ℕ
  V:ℕ
  B:ℕ
  a:ℕ
  x:Fin E→Fin V
  y:Fin E→Fin B
  fits:W a≤128*(E+V+B+a+2)
namespace Graph
def data (g:Graph):Files.Word:=rawEdges g.x g.y (fun _=>false) (fun _=>false)
def fields (g:Graph):Fin 7→ℕ:=widths g.E g.V g.B g.a
def raw (g:Graph):Files.Word:=pair (tuple (values g.E g.V g.B g.a)) g.data
def measured (g:Graph):Files.Word:=Fields.bits (RawFamily.binarySource (by decide:7≤252) g.fields g.data)
def ram (g:Graph):ℤ→Bool:=rows 0 (memory g.data) (whole.rows g.fields)
def capacity (g:Graph):ℕ:=end_.eval g.fields
def count (g:Graph):ℕ:=g.V+g.B
def words (g:Graph):ℕ:=W g.a
def tag (g:Graph) (j:Fin g.count):ℕ:=history g.x g.y g.a j.val
def loc (g:Graph) (j:Fin g.count) (z:Fin g.words):ℕ:=
  vertex ((NativeGraphTable.source.dims 5).eval g.fields)
    ((stride NativeGraphTable.source.dims).eval g.fields) ((offset NativeGraphTable.source.dims).eval g.fields) j.val z.val
theorem input (i:Fin 4):Num raw (fun g=>values g.E g.V g.B g.a i):=(copy raw).first.then_ (tuple_field (fun g:Graph=>values g.E g.V g.B g.a) i)
def headerLimit(g:Graph):ℕ:=128*(g.E+g.V+g.B+g.a+2)
theorem sizePrinted {α:Type} {s:α→Files.Word} {f:α→ℕ} (h:Num s f):
    Num s (fun g=>(f g).size):=
  (NativePublicNumbers.logarithm_from s (fun g=>f g+1) (fun _=>Nat.zero_lt_succ _) h.successor).congr
    (fun g=>congrArg Files.tally (ProbeSlots.size_eq (f g)).symm)
theorem originalNumbers:
    Num raw Graph.E ∧ Num raw Graph.V ∧ Num raw Graph.B ∧ Num raw Graph.a:=
  ⟨input 0,input 1,input 2,input 3⟩
theorem headerBudget:Num raw headerLimit:=by
  obtain ⟨e,v,b,a⟩:=originalNumbers
  let n:=MainUniform.Numbers.const raw
  exact Capped.totalize (MainUniform.Numbers.mul (n 128) (MainUniform.Numbers.plus
    (MainUniform.Numbers.plus (MainUniform.Numbers.plus (MainUniform.Numbers.plus e.computes v.computes) b.computes) a.computes) (n 2)))
theorem wordWidth:Num raw words:=by
  have a:=originalNumbers.2.2.2
  have exp_:Num raw (fun g=>6*g.a):=Capped.totalize (MainUniform.Numbers.mul (MainUniform.Numbers.const raw 6) a.computes)
  have pw(g:Graph):2^(6*g.a)=words g:=(pow_mul (2:ℕ) 6 g.a)
  exact (NativePublicNumbers.power_from raw (fun g=>6*g.a) headerLimit (fun g=>(pw g).trans_le g.fits) exp_ headerBudget).congr
    (fun g=>congrArg Files.tally (pw g))
theorem numericFields:∀i:Fin 7,Num raw (fun g=>g.fields i):=by
  obtain ⟨e,v,b,a⟩:=originalNumbers
  intro i;fin_cases i
  · exact e
  · exact v
  · exact b
  · exact a
  · exact sizePrinted v
  · exact sizePrinted b
  · exact wordWidth
theorem rawData:Prints raw data:=snd_ (fun g:Graph=>tuple (values g.E g.V g.B g.a)) data
theorem loaded:Prints raw measured:=by
  unfold measured
  exact Files.frame raw (by decide:7≤252) fields data numericFields rawData
theorem field (j:Fin 7):Num raw (fun g=>g.fields j):=loaded.then_ (rawTerm (by decide:7≤252) fields data (.var j))
theorem image:Prints raw (fun g=>List.ofFn (fun i:Fin g.capacity=>g.ram i.val)):=by
  obtain ⟨D,o,f,A,e,clk,h⟩:=PermissionExposedSliceFile.ordinary whole (by decide:7≤252) (.constant 0) end_
  apply loaded.raw clk;intro g
  apply (h g.fields g.data).trans
  rw [view_ofFn];apply congrArg List.ofFn;funext i
  change g.ram ((0+i.val:ℕ):ℤ)=g.ram (i.val:ℤ);rw [Nat.zero_add]
theorem correct (g:Graph) (j:Fin g.count) (z:Fin g.words):
    g.loc j z<g.capacity ∧ g.ram (g.loc j z)=decide (g.tag j=z.val):=by
  let q:=NativeGraphTable.source.dims
  have bounds:=NativeGraphTrial.sizes q g.fields
  have ed:(q 0).eval g.fields=g.E:=rfl
  have W_:(q 3).eval g.fields=W g.a:=rfl
  rw [ed,W_] at bounds
  have h:=(prepared (a:=g.a) g.x g.y (fun _=>false) (fun _=>false)).1.labels_ j.val j.isLt z.val z.isLt
  simpa only [loc,←show q=NativeGraphTable.source.dims from rfl,bounds.1,bounds.2] using h
abbrev Site:=At count
def site:=indexed raw count
abbrev Cell:=Σj:Site,Fin j.1.words
def frame_:Cell→Files.Word:=indexed site (fun j:Site=>j.1.words)
theorem root:Prints frame_ (fun z:Cell=>z.1.1.raw):=(copy frame_).first.first
theorem term_ (t:Term 7):Num frame_ (fun z:Cell=>t.eval z.1.1.fields):=
  root.then_ ((loaded.then_ (rawTerm (by decide:7≤252) fields data t)).reindex (fun z:Cell=>z.1.1))
theorem position:Num frame_ (fun z:Cell=>z.1.1.loc z.1.2 z.2):=by
  let t:Fin 5→Term 7:=![NativeGraphTable.source.dims 5,stride NativeGraphTable.source.dims,offset NativeGraphTable.source.dims,.constant 0,.constant 0]
  let store(z:Cell):Fin 5→ℕ:=![ (t 0).eval z.1.1.fields,(t 1).eval z.1.1.fields,(t 2).eval z.1.1.fields,z.1.2.val,z.2.val]
  have all_(i:Fin 5):Num frame_ (fun z=>store z i):=by
    fin_cases i
    · exact term_ (t 0)
    · exact term_ (t 1)
    · exact term_ (t 2)
    · exact (copy frame_).first.second
    · exact (copy frame_).second
  exact (Files.term frame_ (by decide:5≤252) store all_ (vertexT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))).congr
    (fun z=>congrArg Files.tally (located ..))
theorem mark_:Flag frame_ (fun z:Cell=>decide (z.1.1.tag z.1.2=z.2.val)):=by
  let i(z:Cell):Fin z.1.1.capacity:=⟨z.1.1.loc z.1.2 z.2,(correct ..).1⟩
  apply (ProbeRow.bitAt frame_ (fun z=>z.1.1.capacity) (fun z j=>z.1.1.ram j.val) i
    (root.then_ (image.reindex (fun z:Cell=>z.1.1))) position).congr
  intro z;exact congrArg (fun b=>[b]) (correct z.1.1 z.1.2 z.2).2
theorem numeric:Num site (fun j:Site=>j.1.tag j.2):=by
  let n(j:Site):ℕ:=j.1.words
  let val_(j:Site)(i:Fin (n j)):=if j.1.tag j.2=i.val then i.val else 0
  have cap:Num site n:=(copy site).first.then_ ((field 6).reindex (Sigma.fst:Site→Graph))
  have term__:Num frame_ (fun q:Cell=>val_ q.1 q.2):=by
    apply chooseOn frame_ _ _ mark_
    · apply ((copy frame_).second.reindex Subtype.val).congr;intro x
      change Files.tally x.val.2.val=Files.tally (if x.val.1.1.tag x.val.1.2=x.val.2.val then x.val.2.val else 0)
      rw [if_pos (of_decide_eq_true x.property)]
    · apply (constant _ []).congr;intro x
      change []=Files.tally (if x.val.1.1.tag x.val.1.2=x.val.2.val then x.val.2.val else 0)
      rw [if_neg (of_decide_eq_false x.property)];rfl
  apply (Capped.totalize (MainUniform.Labels.sumFin site n val_ (fun j=>Nat.pow_pos (by decide)) cap.computes term__.computes)).congr
  intro x;apply congrArg Files.tally
  let k:Fin (n x):=⟨x.1.tag x.2,history_fits x.1.x x.1.y _⟩
  have e(i:Fin (n x)):(x.1.tag x.2=i.val)↔k=i:=Fin.ext_iff.symm
  change (∑i:Fin (n x),if x.1.tag x.2=i.val then i.val else 0)=_
  simp only [e,Finset.sum_ite_eq,Finset.mem_univ,if_true];rfl
end Graph
end Paper7.OrdinaryMenuPublic.LabelFiles
#print axioms Paper7.OrdinaryMenuPublic.LabelFiles.Graph.numeric
