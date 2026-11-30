import Paper7.NativeValuePackedRows
import Paper7.NativeValueWeightedReadout

/-! An ordinary machine reads any row of a variable rectangular
witness, uses unary exponents with a unique spelling and tests the
canonical spelling against the actual row. A zero-width row is legal. -/
noncomputable section
namespace Paper7.NativeValueOracle.ChoiceGrid
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators
set_option maxHeartbeats 700000
attribute [local irreducible] Prints Computes

structure Grid (α:Type) where
  source:α→Files.Word
  rows:α→ℕ
  cols:α→ℕ
variable {α:Type} (G:Grid α)
def N (a:α):ℕ:=G.rows a*G.cols a
abbrev Guess:=Padding.Var (N G)
def source (v:Guess G):Files.Word:=pair (G.source v.1) (List.ofFn v.2)
abbrev At:=Σv:Guess G,Fin (G.rows v.1)
def At.file (u:At G):Files.Word:=pair (source G u.1) (tally u.2.val)
def row (u:At G):Fin (G.cols u.1.1)→Bool:=fun j=>u.1.2 (finProdFinEquiv (u.2,j))
def word (u:At G):Files.Word:=List.ofFn (row G u)
def value (u:At G):ℕ:=(Padding.hits (word G u)).length

def code (p t:ℕ):Files.Word:=List.replicate t true++List.replicate (p-t) false
def canonical (u:At G):Bool:=decide (word G u=code (G.cols u.1.1) (value G u))

theorem multiply {s:α→Files.Word} {x y:α→ℕ} (a:Prints s (fun v=>tally (x v))) (b:Prints s (fun v=>tally (y v))):
    Prints s (fun v=>tally (x v*y v)):=by
  let ns:=fun v=> ![x v,y v]
  have f (j:Fin 2):Prints s (fun v=>tally (ns v j)):=by fin_cases j;exact a;exact b
  apply (Files.term s (by decide:2≤252) ns f ((Term.var 0).times (.var 1))).congr
  intro v;rw [Term.times_value];rfl

theorem chunk (cols:Prints G.source (fun a=>tally (G.cols a))):Prints (At.file G) (word G):=by
  let s:=At.file G;let p:=copy s;let b:=fun u:At G=>u.1.1
  have width:Prints s (fun u=>tally (G.cols (b u))):=p.first.first.then_ (cols.reindex b)
  have i:Prints s (fun u=>tally u.2.val):=p.second
  have off:=multiply i width
  let ns:=fun u:At G=> ![u.2.val*G.cols (b u),G.cols (b u)]
  have dims (j:Fin 2):Prints s (fun u=>tally (ns u j)):=by fin_cases j;exact off;exact width
  have pre:=frame s (by decide:2≤252) ns (fun u=>List.ofFn u.1.2) dims p.first.second
  obtain ⟨D,o,f,A,e,clk,got⟩:=PermissionExposedSliceFile.ordinary (.empty:Family 2) (by decide) (.var 0) (.var 1)
  apply pre.raw clk;intro u;apply (got (ns u) (List.ofFn u.1.2)).trans
  change view (memory (List.ofFn u.1.2)) (u.2.val*G.cols (b u)) (G.cols (b u))=_
  rw [view_ofFn];apply congrArg List.ofFn;funext j
  let pos:Fin (N G (b u)):=finProdFinEquiv (u.2,j)
  have ix:pos.val=u.2.val*G.cols (b u)+j.val:=by change j.val+G.cols (b u)*u.2.val=_;ac_rfl
  change memory (List.ofFn u.1.2) (↑(u.2.val*G.cols (b u)+j.val):ℤ)=u.1.2 pos
  rw [←ix];exact GlobalParityBareModulusData.read_random u.1.2 pos

theorem hits_code (p t:ℕ):Padding.hits (code p t)=List.replicate t true:=by
  simp [Padding.hits,code,List.flatMap_replicate]
theorem hits_tally (xs:Files.Word):Padding.hits xs=tally (Padding.hits xs).length:=by
  induction xs with
  | nil=>rfl
  | cons b xs ih=>
    cases b
    · exact ih
    · change true::Padding.hits xs=tally ((Padding.hits xs).length+1)
      simp only [tally,List.replicate_succ];exact congrArg (true::·) ih

theorem number (cols:Prints G.source (fun a=>tally (G.cols a))):Prints (At.file G) (fun u=>tally (value G u)):=by
  apply ((chunk G cols).then_ (substitute _ (fun b=>if b then [true] else []))).congr;intro u
  exact hits_tally (word G u)

theorem canonical_file (cols:Prints G.source (fun a=>tally (G.cols a))):Prints (At.file G) (fun u=>[canonical G u]):=by
  let s:=At.file G;let p:=copy s;let b:=fun u:At G=>u.1.1
  have width:=p.first.first.then_ (cols.reindex b);have v:=number G cols
  have rest:Prints s (fun u=>tally (G.cols (b u)-value G u)):=by
    apply ((width.both v).then_ (difference _ _)).congr;intro u
    change tally ((tally (G.cols (b u))).length-(tally (value G u)).length)=_
    simp only [tally,List.length_replicate]
  have zero:Prints s (fun u=>List.replicate (G.cols (b u)-value G u) false):=by
    apply (rest.then_ (substitute _ (fun _=>[false]))).congr;intro u
    rw [←List.map_eq_flatMap,List.map_const'];simp only [tally,List.length_replicate]
  have both:=((chunk G cols).both (v.append zero))
  exact both.then_ (WordCompare.equal.reindex (fun u:At G=>(word G u,code (G.cols (b u)) (value G u))))

end Paper7.NativeValueOracle.ChoiceGrid
#print axioms Paper7.NativeValueOracle.ChoiceGrid.chunk
#print axioms Paper7.NativeValueOracle.ChoiceGrid.canonical_file
