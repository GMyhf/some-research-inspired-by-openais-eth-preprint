import Paper7.NormalBarrierExtensionCached
import Paper7.NormalBarrierSamplingRawMeaning
/-! The fixed trial consumes a literal unfairness-free bit tape. It scans
all rows, records a timeout if a row has no nonzero draw, and supplies
an actual full e-bit word at every vertex lookup even on a timeout. -/
noncomputable section
namespace Paper7.NormalBarrier.ExtensionNetwork
open NativeDfsControl NativeDfsControl.Files NativeDfsExtension NativeDfsExtension.Leaf
open NativeDfsActive NativeValueOracle CircuitLanguages CircuitLanguages.Preparation
open QuotientRecovery WordClass.Physical OwnedTemplateFiles MainUniform.Numbers
open scoped Classical
attribute [local irreducible] Prints

structure Coin where
  host:Source
  seed:Sampling.Seed (K:=host.K) host.width (Sampling.drawBudget host.width)
abbrev Coin.C (q:Coin):=FieldModulus.encoding q.host.n
def Coin.raw (q:Coin):=q.C.raw q.seed
def Coin.file (q:Coin):=pair q.host.cache q.raw.raw
abbrev Coin.width (q:Coin):=q.host.width
def Coin.choice (q:Coin) (i:Fin q.width):=Sampling.first (q.seed i)
def Coin.cell (q:Coin) (i:Fin q.width):=q.C.word (q.choice i)
def Coin.value (q:Coin) (i:Fin q.width):=(q.choice i).getD 0
def Coin.point (q:Coin):Trial:=⟨q.host,q.value⟩
def Coin.ok (q:Coin):Prop:=∀i,q.choice i≠none

theorem Coin.raw_source:Prints Coin.file (fun q=>q.raw.source):=by
  let s:=Coin.file
  have w:Num s Coin.width:=(copy s).first.first.then_ (Source.width_file.reindex Coin.host)
  have tries:Num s (fun q=>Sampling.drawBudget q.width):=
    FieldParameters.logarithm (Capped.totalize (plus (mul (const s 8) w.computes) (const s 8)))
  have e:Num s (fun q=>q.C.e):=(copy s).first.second.length_.congr (fun q=>by
    apply congrArg tally;change q.host.use.field.bytes.length=q.host.n+1
    simp only [BinaryProfile.bytes,List.length_ofFn];rfl)
  exact w.both (tries.both (e.both (copy s).second))

theorem Coin.samples:Prints Coin.file (fun q=>table q.cell):=by
  have tape:Prints Coin.file (fun q=>q.C.tape q.seed):=
    (raw_source.then_ (Sampling.Raw.prepared.reindex Coin.raw)).congr (fun q=>q.C.raw_tape q.seed)
  let rows (q:Coin):=List.ofFn (fun i=>List.ofFn (fun j=>q.C.code (q.seed i j)))
  have physical:Prints Coin.file (fun q=>pair [] (FoldFiles.frames ((rows q).map FoldFiles.frames))):=by
    apply tape.congr;intro q;unfold rows;rw [List.map_ofFn];rfl
  apply (physical.then_ (Sampling.File.independent.reindex rows)).congr
  intro q;dsimp only [rows,Function.comp_def,OwnedTemplateFiles.table];rw [List.map_ofFn];apply congrArg FoldFiles.frames;apply congrArg List.ofFn;funext i
  exact q.C.same_draw (q.seed i)

theorem Coin.cell_empty (q:Coin) (i:Fin q.width):q.cell i=[] ↔ q.choice i=none:=by
  cases eq_:q.choice i with
  | none=>simp [cell,eq_,Sampling.Encoding.word]
  | some z=>
    have pos:0<(q.C.code z).length:=by rw [Sampling.Encoding.width];exact Nat.succ_pos _
    have ne:q.C.code z≠[]:=List.ne_nil_of_length_pos pos
    simp [cell,eq_,Sampling.Encoding.word,ne]

abbrev CoinAt:=At Coin.width
abbrev CoinAt.src:=indexed Coin.file Coin.width

theorem CoinAt.read:Prints CoinAt.src (fun a=>a.1.cell a.2):=
  OwnedTemplateFiles.select (fun a:CoinAt=>a.1.cell) ((copy CoinAt.src).first.then_ (Coin.samples.reindex Sigma.fst)) Sigma.snd (copy CoinAt.src).second

theorem Coin.point_file:Prints Coin.file (fun q=>q.point.cached):=by
  let s:=CoinAt.src
  have env:Prints s (fun a=>a.1.host.use.source):=(constant s (tally 1)).both (copy s).first.first.second
  have zero:Prints s (fun a=>a.1.C.code 0):=by
    apply (env.then_ ((constant_register false).reindex (fun a:CoinAt=>a.1.host.use))).congr
    intro a;have zero_:=FieldBridge.complete_bytes a.1.host.n 0;rw [map_zero] at zero_;exact zero_
  have val:Prints s (fun a=>a.1.C.code (a.1.value a.2)):=by
    apply (CoinAt.read.ifEmpty zero CoinAt.read).congr
    intro a;simp only [List.length_eq_zero_iff,a.1.cell_empty];cases h:a.1.choice a.2 <;>simp [Coin.value,Coin.cell,h,Sampling.Encoding.word]
  have width:Num Coin.file Coin.width:=count Coin.cell Coin.samples
  exact (copy Coin.file).first.both (collect Coin.file Coin.width (fun q j=>q.C.code (q.value j)) width val)

theorem Coin.success_flag:Flag Coin.file (fun q=>decide q.ok):=by
  let missing:=fun q:Coin=>(List.finRange q.width).flatMap (fun j=>if q.choice j=none then [true] else [])
  have width:Num Coin.file Coin.width:=count Coin.cell Coin.samples
  have one:Prints CoinAt.src (fun a=>if a.1.choice a.2=none then [true] else []):=by
    apply (CoinAt.read.ifEmpty (constant _ [true]) (constant _ [])).congr;intro a;simp only [List.length_eq_zero_iff,a.1.cell_empty]
  have all_:Prints Coin.file missing:=ChoiceGrid.collect Coin.file Coin.width _ width one
  apply (all_.ifEmpty (constant _ [true]) (constant _ [false])).congr
  intro q
  have truth:missing q=[] ↔ q.ok:=by
    change (List.finRange q.width).flatMap _=[] ↔ ∀i,q.choice i≠none
    simp [List.flatMap_eq_nil_iff]
  simp only [List.length_eq_zero_iff,truth];by_cases e:q.ok <;>simp [e]
end Paper7.NormalBarrier.ExtensionNetwork
#print axioms Paper7.NormalBarrier.ExtensionNetwork.Coin.point_file
#print axioms Paper7.NormalBarrier.ExtensionNetwork.Coin.success_flag
