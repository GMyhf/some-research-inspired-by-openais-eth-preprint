import Paper7.NativeDfsChildSource
import Paper7.NativeGraphQueryBank

/-! The parent-only graph chooser runs on the raw endpoint bytes
before the two child counters start. No layout, selected ranks,
vertex filter, packet numbering, or child cardinality is supplied. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.Scan
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphTable
open NativeGraphLabels NativeGraphMeasure NativeGraphTrial NativeGraphCounter NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open CircuitLanguages ReductionLanguages

def firstSeven (i:Fin 7):Term 10:=(Term.var i).up.up.up
def surveyGraph:Family 10:=Family.Window.place NativeGraphProgram.whole firstSeven (.constant 0)
def port:Ports 10:=source.up.up.up
def limit:Term 10:=NativeGraphProgram.u.up.up.up
def oldEnd:Term 10:=NativeGraphProgram.end_.up.up.up
def Dterm:Term 10:=(index (k:=7)).up.up
def Gterm:Term 10:=(index (k:=8)).up
def Next:Term 10:=index
def kernel:Family 10:=.seq surveyGraph (prefixTables port limit limit Dterm Gterm oldEnd)
def completeFile:Plan 10:=sourceFile port limit limit Dterm Gterm oldEnd Next
def room:Term 10:=endAddr port oldEnd
def coord (E V B a d g next:ℕ):Fin 10→ℕ:=extend (extend (extend (widths E V B a) d) g) next

theorem graph_rows (t:Fin 7→ℕ) (d g next:ℕ):
    surveyGraph.rows (extend (extend (extend t d) g) next)=NativeGraphProgram.whole.rows t:=by
  rw [surveyGraph,Family.Window.source_rows]
  have args:Family.Window.args firstSeven (extend (extend (extend t d) g) next)=t:=by
    funext j;simp only [Family.Window.args,firstSeven,Term.lifted,Term.eval]
  rw [args]
  have same (r:Row):Flat.relocate ((Term.constant (k:=10) 0).eval (extend (extend (extend t d) g) next)+·) r=r:=by
    cases r;simp [Flat.relocate,Term.eval]
  rw [show Flat.relocate ((Term.constant (k:=10) 0).eval (extend (extend (extend t d) g) next)+·)=id from funext same,List.map_id]

attribute [local irreducible] NativeGraphProgram.whole sourceFile prefixTables surveyGraph

set_option maxHeartbeats 400000 in
theorem kernel_writes (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool) (D:Fin a) (G:Fin 64) (next:ℕ)
    (we:W a≤E+1) (density:packets (graphTag x y a)≤3*E) (bounded:next≤E):
    let t:=coord E V B a D.val G.val next
    let m:=rows 0 (memory (rawEdges x y Y X)) (kernel.rows t)
    text_ (limit.eval t) m (room.eval t) completeFile t=
      Fields.bits (RawFamily.binarySource (by decide:4≤252)
        (values (childE x y (rowGroup x y D) (colGroup x y D) G) (childV (rowGroup x y D) (colGroup x y D) G)
          (packets (graphTag x y a)) next) (childBytes x y D G)):=by
  let t:=coord E V B a D.val G.val next;let sc:=widths E V B a
  let input:=memory (rawEdges x y Y X);let temp:=rows 0 input (NativeGraphProgram.whole.rows sc)
  obtain ⟨ry,pw,_⟩:=prepared (a:=a) x y Y X
  have ready:Ready port t temp (oldEnd.eval t) a x y:=by
    have h:=((ry.lifted D.val).lifted G.val).lifted next
    simpa only [port,oldEnd,t,coord,Term.lifted] using h
  have powers:Powers temp (limit.eval t) (limit.eval t) (oldEnd.eval t):=by
    simpa only [limit,oldEnd,t,coord,Term.lifted] using pw
  have U:limit.eval t=sum_ E V B a:=by simp only [limit,t,coord,Term.lifted];exact budget_ .. 
  have di:Dterm.eval t=D.val:=by simp only [Dterm,t,coord,Term.lifted,index_value]
  have gi:Gterm.eval t=G.val:=by simp only [Gterm,t,coord,Term.lifted,index_value]
  have ni:Next.eval t=next:=index_value .. 
  have dims:W a≤limit.eval t ∧ E+E<limit.eval t ∧ V+B<limit.eval t ∧ packets (graphTag x y a)<limit.eval t ∧ next<limit.eval t:=by
    have enough:=Nat.mul_le_mul_left E (by omega:2≤V+B+2)
    rw [U];unfold sum_;omega
  let counted:=prefixTables port limit limit Dterm Gterm oldEnd
  let out:=rows 0 temp (counted.rows t)
  have state:Counted port limit limit oldEnd t out (room.eval t) x y D G:=
    retained port limit limit Dterm Gterm oldEnd t temp x y ready D G di gi powers dims.1
  let F:=fun q=>Fields.bits (RawFamily.binarySource (by decide:4≤252)
    (values (childE x y (rowGroup x y D) (colGroup x y D) G) (childV (rowGroup x y D) (colGroup x y D) G)
      (packets (graphTag x y a)) q) (childBytes x y D G))
  have result:text_ (limit.eval t) out (room.eval t) completeFile t=F (Next.eval t):=
    original_file port limit limit Dterm Gterm oldEnd Next t out (room.eval t) x y D G state dims.1 dims.2.1 dims.2.2.1 dims.2.2.2.1 di gi (ni.trans_lt dims.2.2.2.2)
  have code:surveyGraph.rows t=NativeGraphProgram.whole.rows sc:=graph_rows sc D.val G.val next
  have image:rows 0 input (kernel.rows t)=out:=
    (rows_append (surveyGraph.rows t) (counted.rows t) input).trans
      (congrArg (fun z=>rows 0 (rows 0 input z) (counted.rows t)) code)
  exact (congrArg (fun m=>text_ (limit.eval t) m (room.eval t) completeFile t) image).trans (result.trans (congrArg F ni))
end Paper7.NativeDfsNetwork.Scan
#print axioms Paper7.NativeDfsNetwork.Scan.kernel_writes
