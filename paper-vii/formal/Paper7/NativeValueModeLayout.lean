import Paper7.NativeValuePackedRows

/-! Only groups that occur in the requested original prefix have
witness bits. The ordinary machine supplies the unique all-zero
assignment to each inactive child in the physical 64-row frame. -/
noncomputable section
namespace Paper7.NativeValueOracle.ModeLayout
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.RingFiles
open CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
variable {α:Type} (job:α→GroupProduct.Job)
attribute [local irreducible] Prints Computes Stage
set_option maxHeartbeats 1200000

abbrev edges (a:α) (g:Fin 64):ℕ:=(ModeMasks.site job (a,g)).n.graph.E
def width (a:α) (g:Fin 64):ℕ:=if g.val<(job a).limit.val then edges job a g else 0
abbrev Work:=PackedRows.W (width job)
abbrev file:=PackedRows.file (width job) (GroupProduct.raw job)
def row (a:α) (g:Fin 64) (x:Fin (width job a g)→Bool):Fin (edges job a g)→Bool:=fun i=>
  if h:g.val<(job a).limit.val then x (Fin.cast (by simp only [width,if_pos h]) i) else false
def expand (v:Work job):ModeMasks.Work job:=⟨v.1,fun g=>row job v.1 g (PackedRows.equivalence (width job) v.1 v.2 g)⟩

theorem flag (g:Fin 64):Prints (GroupProduct.raw job) (fun a=>[decide (g.val<(job a).limit.val)]):=by
  let s:=GroupProduct.raw job
  apply (((constant s (tally g.val)).both (copy s).second).then_ (lessThan _ _)).congr
  intro a;simp only [tally,List.length_replicate]

theorem graph_size (g:Fin 64):Prints (GroupProduct.raw job) (fun a=>tally (edges job a g)):=by
  let s:=GroupProduct.raw job
  have h:=Ticket.changed (fun a=>(job a).z) (fun _=>g) (copy s).first.second (constant s (tally g.val))
  exact h.then_ ((Ticket.geometryField 0).reindex (fun a=>(job a).z.change g))

theorem dimensions (g:Fin 64):Prints (GroupProduct.raw job) (fun a=>tally (width job a g)):=by
  apply (MaskFile.choose (flag job g) (graph_size job g) (constant _ [])).congr
  intro a;by_cases h:g.val<(job a).limit.val <;>simp [width,h,tally]

theorem row_word (h:Prop) [Decidable h] (e:ℕ) (x:Fin (if h then e else 0)→Bool):
    (if decide h then List.ofFn x else List.replicate e false)=
      List.ofFn (fun i:Fin e=>if p:h then x (Fin.cast (by rw [if_pos p]) i) else false):=by
  by_cases yes:h
  · rw [decide_eq_true yes,if_pos rfl]
    apply List.ext_getElem
    · simp only [List.length_ofFn,if_pos yes]
    · intro i hi hj;simp only [List.getElem_ofFn,dif_pos yes];rfl
  · rw [decide_eq_false yes,if_neg Bool.false_ne_true]
    simp only [dif_neg yes,List.ofFn_const]

def active (v:Work job) (g:Fin 64):Bool:=decide (g.val<(job v.1).limit.val)
def small (v:Work job) (g:Fin 64):Files.Word:=List.ofFn (PackedRows.equivalence (width job) v.1 v.2 g)
def zero (v:Work job) (g:Fin 64):Files.Word:=List.replicate (edges job v.1 g) false
def physical (v:Work job) (g:Fin 64):Files.Word:=if active job v g then small job v g else zero job v g

theorem active_file (g:Fin 64):Prints (file job) (fun v=>[active job v g]):=
  (copy (file job)).first.then_ ((flag job g).reindex Sigma.fst)
theorem small_file (g:Fin 64):Prints (file job) (fun v=>small job v g):=
  PackedRows.chunk (width job) (GroupProduct.raw job) (dimensions job) g
theorem zero_file (g:Fin 64):Prints (file job) (fun v=>zero job v g):=by
  have E:Prints (file job) (fun v=>tally (edges job v.1 g)):=(copy (file job)).first.then_ ((graph_size job g).reindex Sigma.fst)
  apply (E.then_ (substitute _ (fun _=>[false]))).congr;intro v
  rw [←List.map_eq_flatMap,List.map_const'];change List.replicate (tally (edges job v.1 g)).length false=_
  rw [tally,List.length_replicate];rfl

theorem physical_file (g:Fin 64):Prints (file job) (fun v=>physical job v g):=
  MaskFile.choose (active_file job g) (small_file job g) (zero_file job g)

attribute [local irreducible] ModeMasks.site PackedRows.equivalence NativeDfsActive.History.Link.site

theorem encoded (v:Work job) (g:Fin 64):physical job v g=ModeMasks.words job (expand job v) g:=by
  unfold physical active small zero ModeMasks.words expand row
  dsimp only
  exact row_word (g.val<(job v.1).limit.val) (edges job v.1 g) (PackedRows.equivalence (width job) v.1 v.2 g)

theorem first_index (v:Work job):(expand job v).1=v.1:=by unfold expand;rfl

attribute [local irreducible] ModeMasks.words physical expand CircuitRace.words

theorem row_file (g:Fin 64):Prints (file job) (fun v=>ModeMasks.words job (expand job v) g):=
  (physical_file job g).congr (fun v=>encoded job v g)

theorem assembled:Prints (file job) (fun v=>ModeMasks.raw job (expand job v)):=by
  let input:=file job
  let rows:=fun v:Work job=>ModeMasks.words job (expand job v)
  have words:Prints input (fun v=>CircuitRace.words (rows v)):=CircuitRace.words_write input rows (row_file job)
  have first_:Prints input (fun v=>(job v.1).source):=(copy input).first
  apply (first_.both words).congr;intro v
  change pair (job v.1).source (CircuitRace.words (ModeMasks.words job (expand job v)))=_
  rw [ModeMasks.raw,first_index]

theorem weights (O:Input→ℕ) (std:CountCompiler.IsCount O) (roots:Archived.OriginalComputes (Mask.read_ (ModeMasks.site job))):
    Stage O (file job) (fun v=>(ModeMasks.bank job (expand job v)).answer):=
  Stage.before (assembled job).computes ((ModeMasks.weights job O std roots).reindex (expand job))

end Paper7.NativeValueOracle.ModeLayout
#print axioms Paper7.NativeValueOracle.ModeLayout.weights
