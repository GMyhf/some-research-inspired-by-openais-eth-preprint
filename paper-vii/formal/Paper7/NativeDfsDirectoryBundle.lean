import Paper7.NativeDfsDirectoryBank
import Paper7.CircuitLanguageScratchFiles

/-! Print one delimited child geometry file followed by its full
owner directory in the very same run of the parent graph chooser. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.Directory.File
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphTable
open NativeGraphLabels NativeGraphMeasure NativeGraphTrial NativeGraphCounter NativeBinary NativeDfsNetwork.Scan
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def owners:Plan 10:=Directory.whole port Scan.limit Scan.limit Dterm Gterm
def bundle:Plan 10:=.seq (expand (fun b=>[true,b]) completeFile) (.seq (literal [false]) owners)

attribute [local irreducible] NativeGraphProgram.whole sourceFile prefixTables surveyGraph
set_option maxHeartbeats 500000 in
theorem written (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool) (D:Fin a) (G:Fin 64) (next:ℕ)
    (we:W a≤E+1) (density:packets (graphTag x y a)≤3*E) (bounded:next≤E):
    let t:=coord E V B a D.val G.val next;let m:=rows 0 (memory (rawEdges x y Y X)) (kernel.rows t)
    let r:=rowGroup x y D;let c:=colGroup x y D
    let child:=RawFamily.binarySource (by decide:4≤252)
      (NativeGraphMeasure.values (childE x y r c G) (childV r c G) (packets (graphTag x y a)) next) (childBytes x y D G)
    text_ (Scan.limit.eval t) m (room.eval t) bundle t=
      Scratch.Map.record (Fields.bits child)++directory (sum_ E V B a) x y D G:=by
  let t:=coord E V B a D.val G.val next;let sc:=widths E V B a
  let input:=memory (rawEdges x y Y X);let temp:=rows 0 input (NativeGraphProgram.whole.rows sc)
  obtain ⟨ry,pw,_⟩:=prepared (a:=a) x y Y X
  have ready:Ready port t temp (oldEnd.eval t) a x y:=by
    have h:=((ry.lifted D.val).lifted G.val).lifted next
    simpa only [port,oldEnd,t,coord,Term.lifted] using h
  have powers:Powers temp (Scan.limit.eval t) (Scan.limit.eval t) (oldEnd.eval t):=by
    simpa only [Scan.limit,oldEnd,t,coord,Term.lifted] using pw
  have U:Scan.limit.eval t=sum_ E V B a:=by simp only [Scan.limit,t,coord,Term.lifted];exact budget_ ..
  have di:Dterm.eval t=D.val:=by simp only [Dterm,t,coord,Term.lifted,index_value]
  have gi:Gterm.eval t=G.val:=by simp only [Gterm,t,coord,Term.lifted,index_value]
  have dims:W a≤Scan.limit.eval t ∧ V+B≤Scan.limit.eval t ∧ packets (graphTag x y a)<Scan.limit.eval t:=by
    have enough:=Nat.mul_le_mul_left E (by omega:2≤V+B+2)
    rw [U];unfold sum_;omega
  let counted:=prefixTables port Scan.limit Scan.limit Dterm Gterm oldEnd
  let out:=rows 0 temp (counted.rows t)
  have state:Counted port Scan.limit Scan.limit oldEnd t out (room.eval t) x y D G:=
    retained port Scan.limit Scan.limit Dterm Gterm oldEnd t temp x y ready D G di gi powers dims.1
  have image:rows 0 input (kernel.rows t)=out:=
    (rows_append (surveyGraph.rows t) (counted.rows t) input).trans
      (congrArg (fun z=>rows 0 (rows 0 input z) (counted.rows t)) (graph_rows sc D.val G.val next))
  have list_:=emitted port Scan.limit Scan.limit Dterm Gterm t out (room.eval t) x y D G state.ready state.powers
    dims.1 dims.2.1 dims.2.2 di gi
  rw [U] at list_
  have graph:=kernel_writes x y Y X D G next we density bounded
  let m:=rows 0 input (kernel.rows t)
  have second:text_ (Scan.limit.eval t) m (room.eval t) owners t=directory (sum_ E V B a) x y D G:=by
    change text_ _ (rows 0 input (kernel.rows t)) _ (Directory.whole port Scan.limit Scan.limit Dterm Gterm) t=_
    rw [image,show Scan.limit.eval t=sum_ E V B a from U];exact list_
  dsimp only
  change text_ (Scan.limit.eval t) m (room.eval t) (expand (fun b=>[true,b]) completeFile) t++
    (text_ _ m _ (literal [false]) t++text_ _ m _ owners t)=_
  rw [expanded,literal_,second,show text_ (Scan.limit.eval t) m (room.eval t) completeFile t=_ from graph]
  rw [Scratch.Map.record,Scratch.Map.pairs,List.append_assoc]
end Paper7.NativeDfsNetwork.Directory.File
#print axioms Paper7.NativeDfsNetwork.Directory.File.written
