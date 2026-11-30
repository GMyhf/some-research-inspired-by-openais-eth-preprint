import Paper7.NormalBarrierBinaryPathGeometry
import Paper7.NormalBarrierBinaryPathOldPorts
/-! The layout reads the authentic old edge endpoints and the input
list of witness tap positions. It computes redirects by a bounded scan
over those names, with no supplied inverse dictionary. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.Geometry
open NativeDfsControl NativeDfsControl.Files NativeValueOracle NativeDfsActive
open OwnedTemplateFiles WordClass.Physical NativePublicNumbers StatePath
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical BigOperators
attribute [local irreducible] Prints Computes
def Job.taps (p:Job):=table (fun i=>tally (p.q.wire i).val)
def Job.input (p:Job):=pair p.a.raw p.taps
abbrev Count (v:Job→ℕ):=Num Job.input v
theorem hfield (i:Fin 7):Num Job.input (fun p=>p.a.base.fields i):=
  (copy Job.input).first.first.then_ ((OriginalGraph.field i).reindex (fun p:Job=>p.a.base))
theorem oldE:Count (fun p=>p.a.graph.E):=hfield 0
theorem oldV:Count (fun p=>p.a.graph.V):=hfield 1
theorem oldH:Count (fun p=>p.a.graph.H):=hfield 2
theorem oldRows:Count (fun p=>p.a.graph.V+p.a.graph.H):=oldV.tallyAdd oldH
theorem marks:Count (fun p=>p.a.width):=count (fun p:Job=>fun i=>tally (p.q.wire i).val) (copy Job.input).second
theorem bits:Count (fun p=>Width p.a):=
  FieldParameters.logarithm (marks.then_ (degreeBytes.reindex (fun p:Job=>p.a.width)))
theorem blocks:Count (fun p=>Blocks p.a):=
  (quotient_from Job.input (fun p=>p.a.width) (fun p=>Width p.a) (fun p=>bundle_pos p.a.width) marks bits).successor
theorem linkCount:Count (fun p=>Links p.a):=
  oldE.tallyAdd (marks.tallyAdd (marks.tallyAdd (ChoiceGrid.multiply blocks.successor bits)))
theorem vertexCount:Count (fun p=>Vertices p.a):=oldRows.tallyAdd (marks.tallyAdd blocks.successor.successor)
theorem scale:Count (fun p=>max 3 (Links p.a*2)):=FieldParameters.maximum (constant _ (tally 3))
  (ChoiceGrid.multiply linkCount (constant _ (tally 2)))
theorem valence:Count (fun p=>max p.a.graph.delta (3*Width p.a)):=FieldParameters.maximum (hfield 4)
  (ChoiceGrid.multiply (constant _ (tally 3)) bits)
abbrev Old:=At (fun p:Job=>p.a.graph.E)
abbrev Mark:=At (fun p:Job=>p.a.width)
def oldInput:=indexed Job.input (fun p=>p.a.graph.E)
def markInput:=indexed Job.input (fun p=>p.a.width)
theorem oldName (side:Bool):Num oldInput (fun e=>OldPorts.name side ⟨e.1.a.base,e.2⟩):=
  (((copy oldInput).first.first.first).both (copy oldInput).second).then_
    ((OldPorts.number side).reindex (fun e:Old=>(⟨e.1.a.base,e.2⟩:OldPorts.Request)))
theorem tapName:Num markInput (fun p=>(p.1.q.wire p.2).val):=
  OwnedTemplateFiles.select (fun p:Mark=>fun i=>tally (p.1.q.wire i).val) (copy markInput).first.second Sigma.snd (copy markInput).second
abbrev Pair:=At (fun e:Old=>e.1.a.width)
def toMark (e:Pair):Mark:=⟨e.1.1,e.2⟩
def score (e:Old) (i:Fin e.1.a.width):ℕ:=if e.1.q.wire i=e.2 then i.val+1 else 0
def hit (e:Old):=∑i,score e i
theorem score_read:Num (indexed oldInput (fun e=>e.1.a.width)) (fun k=>score k.1 k.2):=by
  let src:=indexed oldInput (fun e=>e.1.a.width)
  have nat:Num src (fun k=>(k.1.1.q.wire k.2).val):=
    ((copy src).first.first.both (copy src).second).then_ (tapName.reindex toMark)
  have same:=Rows.present nat (copy src).first.second
  apply (NativeDfsLeaf.MaskFile.choose same (copy src).second.successor (constant src [])).congr
  intro s
  simp only [decide_eq_true_eq,Rows.tallyEq,score]
  by_cases h:(s.1.1.q.wire s.2).val=s.1.2.val
  · rw [if_pos h,if_pos (Fin.ext h)]
  · rw [if_neg h,if_neg (fun eq_=>h (congrArg Fin.val eq_))];rfl
theorem hit_read:Num oldInput hit:=
  ChoiceGrid.sum_file score ((copy oldInput).first.then_ (marks.reindex Sigma.fst)) score_read
theorem hit_correct (e:Old):hit e=(BitPath.wireAt e.1.q.host e.2).elim 0 (fun i=>i.val+1):=by
  cases h:BitPath.wireAt e.1.q.host e.2 with
  | none=>
    have miss (i:Fin e.1.a.width):e.1.q.wire i≠e.2:=by
      intro eq_
      have wh:=BitPath.wireAt_named e.1.q.host e.1.separate i
      change BitPath.wireAt e.1.q.host (e.1.q.wire i)=_ at wh
      simp [eq_,h] at wh
    simp [hit,score,miss]
  | some i=>
    have good:e.1.q.wire i=e.2:=BitPath.wireAt_sound e.1.q.host h
    change (∑j,score e j)=i.val+1
    rw [Finset.sum_eq_single i,score,if_pos good]
    · intro j _ neq
      exact if_neg (fun eq_=>neq (e.1.separate (eq_.trans good.symm)))
    · simp
theorem atTap (side:Bool):Num markInput (fun p=>OldPorts.name side ⟨p.1.a.base,p.1.q.wire p.2⟩):=
  ((copy markInput).first.first.first.both tapName).then_ ((OldPorts.number side).reindex
    (fun p:Mark=>(⟨p.1.a.base,p.1.q.wire p.2⟩:OldPorts.Request)))
end Paper7.NormalBarrier.BinaryPath.Geometry
#print axioms Paper7.NormalBarrier.BinaryPath.Geometry.hit_read
#print axioms Paper7.NormalBarrier.BinaryPath.Geometry.hit_correct
