import Paper7.NormalBarrierBinaryPathRecordOrder
/-! Emit the actual binary root geometry by scanning the original
taps and walking the publicly computed consecutive groups. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.Geometry
open NativeDfsControl NativeDfsControl.Files NativeValueOracle NativeDfsActive
open OwnedTemplateFiles WordClass.Physical StatePath BitPath
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes
theorem subNum {α:Type} {src:α→Word} {x y:α→ℕ} (a:Num src x) (b:Num src y):
    Num src (fun p=>x p-y p):=by
  apply ((a.both b).then_ (difference _ _)).congr;intro p;simp only [tally,List.length_replicate]
theorem leftOld (side:Bool):Num oldInput (fun e=>(vertex e.1.a (BitPath.endpoint e.1.q.host (BitPath.old e.2) side)).val):=by
  cases side with
  | false=>exact oldName false
  | true=>
    have V:=((copy oldInput).first.then_ (oldV.reindex Sigma.fst))
    have P:=((copy oldInput).first.then_ (oldRows.reindex Sigma.fst))
    have orig:=V.tallyAdd (oldName true)
    have target:=P.tallyAdd (subNum hit_read (constant oldInput (tally 1)))
    apply (hit_read.ifEmpty orig target).congr;intro e
    rw [hit_correct]
    cases h:BitPath.wireAt e.1.q.host e.2 with
    | none=>simp [BitPath.endpoint,h,tally,OldPorts.name,vertex,sumIds];rfl
    | some i=>simp [BitPath.endpoint,h,tally,vertex,sumIds]

theorem leftStub (side:Bool):Num markInput (fun p=>(vertex p.1.a (BitPath.endpoint p.1.q.host (BitPath.stub p.2) side)).val):=by
  cases side
  · exact ((copy markInput).first.then_ (oldRows.reindex Sigma.fst)).tallyAdd (copy markInput).second
  · exact ((copy markInput).first.then_ (oldV.reindex Sigma.fst)).tallyAdd (atTap true)
theorem leftCopy (side:Bool):Num markInput (fun p=>(vertex p.1.a (BitPath.endpoint p.1.q.host (BitPath.copy p.2) side)).val):=by
  have P:=(copy markInput).first.then_ (oldRows.reindex Sigma.fst)
  cases side
  · exact P.tallyAdd (copy markInput).second
  · have w:=(copy markInput).first.then_ (marks.reindex Sigma.fst)
    have b:=(copy markInput).first.then_ (bits.reindex Sigma.fst)
    exact P.tallyAdd (w.tallyAdd (NativePublicNumbers.quotient_from markInput _ _ (fun p:Mark=>bundle_pos p.1.a.width)
      (copy markInput).second b))
abbrev Thread:=At (fun p:Job=>Blocks p.a+1)
abbrev Position:=At (fun p:Thread=>Width p.1.a)
def threadInput:=indexed Job.input (fun p=>Blocks p.a+1)
def positionInput:=indexed threadInput (fun p=>Width p.1.a)
def Position.p (p:Position):Job:=p.1.1
def Position.e (p:Position):Wire p.p.a:=BitPath.bundle p.1.2 p.2
theorem threadRoot:Prints positionInput (Job.input∘Position.p):=(copy positionInput).first.first
theorem leftBundle (side:Bool):Num positionInput (fun p=>(vertex (Position.p p).a (BitPath.endpoint (Position.p p).q.host (Position.e p) side)).val):=by
  have P:=threadRoot.then_ (oldRows.reindex Position.p)
  have w:=threadRoot.then_ (marks.reindex Position.p)
  have g:=threadRoot.then_ (blocks.reindex Position.p)
  have j:Num positionInput (fun p=>p.1.2.val):=(copy positionInput).first.second
  cases side with
  | false=>
    have pred:=subNum j (constant _ (tally 1))
    apply (j.ifEmpty (P.tallyAdd (w.tallyAdd g)) (P.tallyAdd (w.tallyAdd pred))).congr;intro p
    by_cases h:0<p.1.2.val
    · have nz:p.1.2.val≠0:=by omega
      simp [tally,h,nz,Position.e,BitPath.endpoint,BitPath.before,vertex,sumIds]
    · have z:p.1.2.val=0:=by omega
      simp [tally,z,Position.e,BitPath.endpoint,BitPath.before,vertex,sumIds,bools]
  | true=>
    have test:=ChoiceGrid.compare j.successor g
    apply (NativeDfsLeaf.MaskFile.choose test (P.tallyAdd (w.tallyAdd j)) (P.tallyAdd (w.tallyAdd g.successor))).congr
    intro p;by_cases h:p.1.2.val<Blocks (Position.p p).a
    · simp [h,tally,Position.e,BitPath.endpoint,BitPath.after,vertex,sumIds];omega
    · simp [h,tally,Position.e,BitPath.endpoint,BitPath.after,vertex,sumIds,bools];omega

theorem both_file {α:Type} (src:α→Word) (p:α→Job) (e:(a:α)→Wire (p a).a) (raw:Prints src (Job.input∘p))
    (number:Num src (fun t=>(wire (p t).a (e t)).val))
    (end_:∀side, Num src (fun t=>(vertex (p t).a (BitPath.endpoint (p t).q.host (e t) side)).val)):
    Prints src (fun t=>bothRows (p t) (e t)):=by
  have cols:=raw.then_ (linkCount.reindex p)
  have rows:=raw.then_ (vertexCount.reindex p)
  have cw:=GlobalLayout.CNFGraph.size_from src _ cols
  have rw_:=GlobalLayout.CNFGraph.size_from src _ rows
  have column:=binaryId src _ _ cw number (fun t=>(wire (p t).a (e t)).isLt.trans (Nat.size_le.mp le_rfl))
  have suffix:=column.append (constant src [false,false])
  have left (side:Bool):Prints src (fun t=>row (p t) (e t) side):=
    (binaryId src _ _ rw_ (end_ side) (fun t=>(vertex (p t).a _).isLt.trans (Nat.size_le.mp le_rfl))).append suffix
  exact (left false).append (left true)

theorem oldRow:Prints oldInput (fun t=>bothRows t.1 (BitPath.old t.2)):=
  both_file _ Sigma.fst _ (copy oldInput).first (copy oldInput).second leftOld
theorem stubRow:Prints markInput (fun t=>bothRows t.1 (BitPath.stub t.2)):=
  both_file _ Sigma.fst _ (copy markInput).first
    (((copy markInput).first.then_ (oldE.reindex Sigma.fst)).tallyAdd (copy markInput).second) leftStub
theorem copyRow:Prints markInput (fun t=>bothRows t.1 (BitPath.copy t.2)):=
  both_file _ Sigma.fst _ (copy markInput).first
    (((copy markInput).first.then_ (oldE.reindex Sigma.fst)).tallyAdd
      (((copy markInput).first.then_ (marks.reindex Sigma.fst)).tallyAdd (copy markInput).second)) leftCopy
theorem threadRow:Prints positionInput (fun t=>bothRows (Position.p t) (Position.e t)):=by
  have E:=threadRoot.then_ (oldE.reindex Position.p)
  have w:=threadRoot.then_ (marks.reindex Position.p)
  have b:=threadRoot.then_ (bits.reindex Position.p)
  have k:=ChoiceGrid.multiply b (copy positionInput).first.second
  exact both_file _ Position.p Position.e threadRoot (E.tallyAdd (w.tallyAdd (w.tallyAdd ((copy positionInput).second.tallyAdd k)))) leftBundle

theorem produce:Prints Job.input emitted:=by
  have L:=ChoiceGrid.collect Job.input (fun p=>p.a.graph.E) (fun p e=>bothRows p (BitPath.old e)) oldE oldRow
  have T:=ChoiceGrid.collect Job.input (fun p=>p.a.width) (fun p i=>bothRows p (BitPath.stub i)) marks stubRow
  have C:=ChoiceGrid.collect Job.input (fun p=>p.a.width) (fun p i=>bothRows p (BitPath.copy i)) marks copyRow
  have single:=ChoiceGrid.collect threadInput (fun p=>Width p.1.a) (fun p h=>bothRows p.1 (BitPath.bundle p.2 h))
    ((copy threadInput).first.then_ (bits.reindex Sigma.fst)) threadRow
  have loop:=ChoiceGrid.collect Job.input (fun p=>Blocks p.a+1)
    (fun p j=>(List.finRange (Width p.a)).flatMap (fun h=>bothRows p (BitPath.bundle j h))) blocks.successor single
  apply (L.append (T.append (C.append loop))).congr;intro p;simp only [emitted,collect_order]
theorem parameters (j:Fin 7):Num Job.input (fun p=>(p.original []).fields j):=by
  fin_cases j
  · exact ChoiceGrid.multiply linkCount (constant _ (tally 2))
  · exact vertexCount
  · exact linkCount
  · exact scale
  · exact valence
  · exact constant _ (tally 1)
  · exact constant _ (tally 1)
theorem originalFile {α:Type} {src:α→Word} (p:α→Job) (d:α→Word)
    (start_:Prints src (Job.input∘p)) (descriptor:Prints src d):
    Prints src (fun x=>((p x).original (d x)).source):=by
  have fields:=start_.then_ ((tuple_written Job.input (fun p=>(p.original []).fields) parameters).reindex p)
  have rows:=start_.then_ (produce.reindex p)
  exact fields.both ((rows.congr (fun x=>(numbered (p x) (d x)).symm)).both descriptor)
end Paper7.NormalBarrier.BinaryPath.Geometry
#print axioms Paper7.NormalBarrier.BinaryPath.Geometry.produce
#print axioms Paper7.NormalBarrier.BinaryPath.Geometry.originalFile
