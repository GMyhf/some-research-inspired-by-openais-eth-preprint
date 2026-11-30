import Paper7.NativeDfsPacketPortMasks
/-! The packet membership file is produced from the untouched parent
edge records and three measured identifiers. Choosing or computing
an occupancy table is part of the ordinary printer's time. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.PacketPorts
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphTable NativeGraphLabels
open NativeDfsNetwork.Scan NativeGraphTrial NativeGraphCounter NativeBinary NativeGraphMeasure
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def sheet:Plan 10:=.seq (part false port Scan.limit Scan.limit Dterm Gterm Next) (part true port Scan.limit Scan.limit Dterm Gterm Next)

def masks (x:Fin E→Fin V) (y:Fin E→Fin H) (d:Fin a) (g:Fin 64) (p:Fin (packets (graphTag x y a))):List Bool:=
  List.ofFn (present false x y d g p)++List.ofFn (present true x y d g p)

attribute [local irreducible] NativeGraphProgram.whole sourceFile prefixTables surveyGraph
set_option maxHeartbeats 400000 in
theorem written (x:Fin E→Fin V) (y:Fin E→Fin H) (Y X:Fin E→Bool) (d:Fin a) (g:Fin 64) (p:Fin (packets (graphTag x y a)))
    (w:W a≤E+1):
    let v:=coord E V H a d.val g.val p.val;let m:=rows 0 (memory (rawEdges x y Y X)) (kernel.rows v)
    text_ (Scan.limit.eval v) m (room.eval v) sheet v=masks x y d g p:=by
  let v:=coord E V H a d.val g.val p.val;let sc:=widths E V H a;let raw:=memory (rawEdges x y Y X)
  let tmp:=rows 0 raw (NativeGraphProgram.whole.rows sc)
  obtain ⟨done_,pw,_⟩:=NativeGraphTable.prepared (a:=a) x y Y X
  have ready:Ready port v tmp (oldEnd.eval v) a x y:=by
    have h:=((done_.lifted d.val).lifted g.val).lifted p.val
    simpa only [port,oldEnd,v,coord,Term.lifted] using h
  have powers:Powers tmp (Scan.limit.eval v) (Scan.limit.eval v) (oldEnd.eval v):=by simpa only [Scan.limit,oldEnd,v,coord,Term.lifted] using pw
  have U:Scan.limit.eval v=sum_ E V H a:=by simp only [Scan.limit,v,coord,Term.lifted];exact budget_ ..
  have room_:W a≤Scan.limit.eval v ∧ E≤Scan.limit.eval v:=by rw [U];unfold sum_;omega
  have dj:Dterm.eval v=d.val:=by simp only [Dterm,v,coord,Term.lifted,index_value]
  have gj:Gterm.eval v=g.val:=by simp only [Gterm,v,coord,Term.lifted,index_value]
  have pk:Next.eval v=p.val:=index_value ..
  let counted:=prefixTables port Scan.limit Scan.limit Dterm Gterm oldEnd;let out:=rows 0 tmp (counted.rows v)
  have state:Counted port Scan.limit Scan.limit oldEnd v out (room.eval v) x y d g:=
    retained port Scan.limit Scan.limit Dterm Gterm oldEnd v tmp x y ready d g dj gj powers room_.1
  have image:rows 0 raw (kernel.rows v)=out:=(rows_append (surveyGraph.rows v) (counted.rows v) raw).trans
    (congrArg (fun z=>rows 0 (rows 0 raw z) (counted.rows v)) (graph_rows sc d.val g.val p.val))
  dsimp only;rw [image]
  exact congrArg₂ List.append (emitted false port Scan.limit Scan.limit Dterm Gterm Next v out _ x y state.ready state.powers d g p dj gj pk room_.1 room_.2)
    (emitted true port Scan.limit Scan.limit Dterm Gterm Next v out _ x y state.ready state.powers d g p dj gj pk room_.1 room_.2)

open NativeGraphQuery Directory.File

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃F:Input→Input,∃A e:ℕ,PrintsWithin D o F (fun n=>A*(n+1)^e) ∧
    ∀E V H a (x:Fin E→Fin V) (y:Fin E→Fin H) (Y X:Fin E→Bool) (d:Fin a) (g:Fin 64) (p:Fin (packets (graphTag x y a))),
    W a≤E+1→Fields.bits (F (RawFamily.binarySource (by decide:14≤252) (parentDims E V H a d.val g.val p.val) (rawEdges x y Y X)))=masks x y d g p:=by
  obtain ⟨D,o,F,A,e,clk,measured'⟩:=measure_file
  obtain ⟨M,m,Q,B,b,print,write⟩:=Stream.physical (by decide:19≤252) build (NativeGraphEmbed.place sheet args10 base smallLimit) smallLimit finish
  obtain ⟨C,k,both⟩:=NativeGraphProgram.composed clk print
  refine ⟨call D o M,Preparation.slot o m,Q∘F,C,k,both,?_⟩
  intro E V H a x y Y X d g p w
  let fields:=parentDims E V H a d.val g.val p.val;let xs:=rawEdges x y Y X;let v:=observed fields;let t:=coord E V H a d.val g.val p.val
  have key:Family.Window.args args10 v=t:=arg_values fields
  have size_:smallLimit.eval v=Scan.limit.eval t:=(Family.Window.term_value ..).trans (congrArg (Scan.limit.eval ·) key)
  have U:Scan.limit.eval t=sum_ E V H a:=by simp only [Scan.limit,t,coord,Term.lifted];exact budget_ ..
  have pos:0<smallLimit.eval v:=by rw [size_,U];unfold sum_;omega
  have first_:F (RawFamily.binarySource (by decide) fields xs)=measured fields xs:=measured' fields xs w d.isLt.le
  have mid:=relocated sheet fields x y Y X
  change Fields.bits (Q (F _))=_;rw [first_]
  exact (write v (pre fields xs) pos).trans (mid.trans (written x y Y X d g p w))
end Paper7.NativeDfsNetwork.PacketPorts
#print axioms Paper7.NativeDfsNetwork.PacketPorts.ordinary
