import Paper7.NormalBarrierEntryDirectory
/-! The public source stores each acceptance circuit and each witness circuit once.
A point trial supplies its weights separately. The directory writer scans the actual
owner names and copies the original circuits into their weighted entries. -/
noncomputable section
namespace Paper7.NormalBarrier.OwnedTemplateFiles
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open QuotientRecovery CircuitLanguages CircuitLanguages.Preparation
attribute [local irreducible] Prints
structure Site where
  ports : ℕ
  hidden : ℕ
  accept : Word
def Site.file (v:Site):=pair (tally v.ports) (pair (tally v.hidden) v.accept)
structure Mark where
  owner : ℕ
  test : Word
def Mark.file (m:Mark):=pair (tally m.owner) m.test
structure Layout where
  context_ : Word
  zero : Word
  one : Word
  sites : ℕ
  atSite : Fin sites→Site
  width : ℕ
  marks : Fin width→Mark
  weights : Fin width→Word
def table (v:Fin n→Word):=FoldFiles.frames (List.ofFn v)
def Layout.graph (a:Layout):=pair (table (Site.file ∘ a.atSite)) (table (Mark.file ∘ a.marks))
def Layout.source (a:Layout):=pair (pair a.context_ (pair a.zero a.one)) (pair a.graph (table a.weights))
def atom (test no yes:Word):=pair test (pair no yes)
def Layout.marked (a:Layout) (i:Fin a.sites) (j:Fin a.width):Word:=
  if (a.marks j).owner=i.val then atom (a.marks j).test a.one (a.weights j)
  else atom (a.atSite i).accept a.one a.one
def Layout.vertex (a:Layout) (i:Fin a.sites):Word:=
  let s:=a.atSite i
  pair (tally s.ports) (pair (tally s.hidden) (pair (tally (a.width+1))
    (pair (atom s.accept a.zero a.one) (table (a.marked i)))))
def Layout.directory (a:Layout):=pair a.context_ (table a.vertex)

theorem select {α:Type} {src:α→Word} {n:α→ℕ} (f:(a:α)→Fin (n a)→Word)
    (fs:Prints src (fun a=>table (f a))) (i:(a:α)→Fin (n a)) (k:Num src (fun a=>(i a).val)):
    Prints src (fun a=>f a (i a)):=by
  let ix (a:α):Fin (List.ofFn (f a)).length:=⟨(i a).val,by simp⟩
  exact (item fs ix k).congr (by intro a;simp [ix])
theorem count {α:Type} {src:α→Word} {n:α→ℕ} (f:(a:α)→Fin (n a)→Word)
    (fs:Prints src (fun a=>table (f a))):Num src n:=
  (frame_count fs).congr (by intro a;simp)
theorem frames_spelling (f:Fin n→Word):table f=(List.finRange n).flatMap (fun j=>pair (f j) []):=by
  rw [table,List.ofFn_eq_map]
  generalize List.finRange n=ls
  induction ls with
  | nil=>rfl
  | cons x xs ih=>simp only [List.map_cons,FoldFiles.frames,List.flatMap_cons];rw [ih];simp [pair,Relativized.Counter.Tagged.pairWord,List.append_assoc]
theorem collect {α:Type} (src:α→Word) (n:α→ℕ) (f:(a:α)→Fin (n a)→Word)
    (size:Num src n) (row:Prints (indexed src n) (fun v=>f v.1 v.2)):
    Prints src (fun a=>table (f a)):=
  (ChoiceGrid.collect src n (fun a j=>pair (f a j) []) size (row.both (constant _ []))).congr (fun a=>(frames_spelling (f a)).symm)
abbrev AtSite:=At Layout.sites
def AtSite.source:=indexed Layout.source Layout.sites
abbrev AtSite.width (v:AtSite):=v.1.width
abbrev AtMark:=At AtSite.width
def AtMark.source:=indexed AtSite.source AtSite.width
def AtSite.site (v:AtSite):=v.1.atSite v.2
theorem AtSite.actual:Prints AtSite.source (Site.file ∘ AtSite.site):=
  select (fun v:AtSite=>Site.file ∘ v.1.atSite) (copy AtSite.source).first.second.first.first Sigma.snd (copy AtSite.source).second
theorem AtSite.written_width:Num AtSite.source AtSite.width:=
  count (fun v:AtSite=>Mark.file ∘ v.1.marks) (copy AtSite.source).first.second.first.second
theorem AtMark.actual:Prints AtMark.source (fun k=>(k.1.1.marks k.2).file):=
  select (fun v:AtMark=>Mark.file ∘ v.1.1.marks) (copy AtMark.source).first.first.second.first.second Sigma.snd (copy AtMark.source).second
theorem AtMark.weight:Prints AtMark.source (fun k=>k.1.1.weights k.2):=
  select (fun v:AtMark=>v.1.1.weights) (copy AtMark.source).first.first.second.second Sigma.snd (copy AtMark.source).second
theorem AtMark.own:Flag AtMark.source (fun k=>decide ((k.1.1.marks k.2).owner=k.1.2.val)):=by
  let A:=fun k:AtMark=>tally (k.1.1.marks k.2).owner
  let B:=fun k:AtMark=>tally k.1.2.val
  have cmp:Prints AtMark.source (fun k=>[decide (A k=B k)]):=
    (AtMark.actual.first.both (copy AtMark.source).first.second).then_ (WordCompare.equal.reindex (fun k:AtMark=>(A k,B k)))
  apply cmp.congr;intro k;congr 2
  apply propext;constructor
  · intro same;simpa only [A,B,tally,List.length_replicate] using congrArg List.length same
  · exact congrArg tally
theorem AtMark.atom_file:Prints AtMark.source (fun k=>k.1.1.marked k.1.2 k.2):=by
  have off:Prints AtMark.source (fun k=>k.1.1.one):=(copy AtMark.source).first.first.first.second.second
  have ac:Prints AtMark.source (fun k=>(k.1.1.atSite k.1.2).accept):=
    (copy AtMark.source).first.then_ (AtSite.actual.second.second.reindex Sigma.fst)
  apply (NativeDfsLeaf.MaskFile.choose AtMark.own (AtMark.actual.second.both (off.both AtMark.weight))
    (ac.both (off.both off))).congr
  intro k;by_cases h:(k.1.1.marks k.2).owner=k.1.2.val <;>simp [Layout.marked,atom,h]
theorem AtSite.written:Prints AtSite.source (fun v=>v.1.vertex v.2):=by
  have body:=collect AtSite.source AtSite.width (fun v=>v.1.marked v.2) AtSite.written_width AtMark.atom_file
  let env:=(copy AtSite.source).first.first
  have first:=AtSite.actual.second.second.both (env.second.first.both env.second.second)
  exact AtSite.actual.first.both (AtSite.actual.second.first.both (AtSite.written_width.successor.both (first.both body)))
theorem print_directory:Prints Layout.source Layout.directory:=by
  have len:=count (fun a:Layout=>Site.file ∘ a.atSite) (copy Layout.source).second.first.first
  exact (copy Layout.source).first.first.both (collect Layout.source Layout.sites Layout.vertex len AtSite.written)
end Paper7.NormalBarrier.OwnedTemplateFiles
#print axioms Paper7.NormalBarrier.OwnedTemplateFiles.print_directory
