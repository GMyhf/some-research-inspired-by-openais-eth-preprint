import Paper7.NativeValueOrdinarySource
import Paper7.CircuitRaceFilePrimitives

/-! An ordinary suffix after the single batch may compute on the entire
returned file. Independent batches share one actual oracle round and
their lengths are measured from their written queries before that round. -/
noncomputable section
namespace Paper7.NativeValueOracle
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages

theorem OneRound.measured {α:Type} {A:Files.Word→Bool} {src out:α→Files.Word}
    (h:OneRound A src out):Prints src (fun a=>tally (out a).length):=by
  obtain ⟨calls,made,same⟩:=h
  let run_:=batch made (fun _=>false)
  apply run_.erased.length_.congr;intro a;rw [←same,List.length_map,List.length_map]

theorem OneRound.paired {α:Type} (O:Input→ℕ) (std:CountCompiler.IsCount O) {src u v:α→Files.Word}
    (left:OneRound (CountBits.oracle O) src u) (right:OneRound (CountBits.oracle O) src v):
    OneRound (CountBits.oracle O) src (fun a=>pair (u a) (v a)):=by
  have hdr:=OneRound.ordinary O std (left.measured.append (constant src [false])).computes
  apply ((hdr.append left).append right).congr;intro a
  simp only [Files.pair,Counter.Tagged.pairWord,Fields.unary,tally,List.append_assoc]

def Stage {α:Type} (O:Input→ℕ) (src out:α→Files.Word):Prop:=
  ∃response:α→Files.Word,OneRound (CountBits.oracle O) src response ∧ Computes response out

theorem Stage.asked {α:Type} {O:Input→ℕ} {src out:α→Files.Word}
    (h:OneRound (CountBits.oracle O) src out):Stage O src out:=⟨out,h,(copy out).computes⟩
theorem Stage.ordinary {α:Type} (O:Input→ℕ) (std:CountCompiler.IsCount O) {src out:α→Files.Word}
    (h:Computes src out):Stage O src out:=Stage.asked (OneRound.ordinary O std h)
theorem Stage.after {α:Type} {O:Input→ℕ} {src mid out:α→Files.Word}
    (h:Stage O src mid) (op:Computes mid out):Stage O src out:=by
  obtain ⟨r,c,k⟩:=h;exact ⟨r,c,k.then_ op⟩
theorem Stage.before {α:Type} {O:Input→ℕ} {src mid out:α→Files.Word}
    (h:Computes src mid) (op:Stage O mid out):Stage O src out:=by
  obtain ⟨r,c,k⟩:=op;exact ⟨r,OneRound.before h c,k⟩
theorem Stage.reindex {α β:Type} {O:Input→ℕ} {src out:α→Files.Word}
    (h:Stage O src out) (f:β→α):Stage O (src∘f) (out∘f):=by
  obtain ⟨r,c,k⟩:=h;exact ⟨r∘f,c.reindex f,k.reindex f⟩
theorem Stage.both {α:Type} (O:Input→ℕ) (std:CountCompiler.IsCount O) {src u v:α→Files.Word}
    (left:Stage O src u) (right:Stage O src v):Stage O src (fun a=>pair (u a) (v a)):=by
  obtain ⟨l,lc,ls⟩:=left;obtain ⟨r,rc,rs⟩:=right
  let src':=fun a=>pair (l a) (r a)
  exact ⟨src',lc.paired O std rc,((copy src').first.computes.then_ ls).both ((copy src').second.computes.then_ rs)⟩
theorem Stage.words {α:Type} (O:Input→ℕ) (std:CountCompiler.IsCount O) (src:α→Files.Word) (n:ℕ)
    (f:α→Fin n→Files.Word) (ops:∀i,Stage O src (fun a=>f a i)):
    Stage O src (fun a=>CircuitRace.words (f a)):=by
  induction n with
  | zero=>exact Stage.ordinary O std (constant src []).computes
  | succ n ih=>exact (ops 0).both O std (ih (fun a i=>f a i.succ) (fun i=>ops i.succ))
theorem Stage.congr {α:Type} {O:Input→ℕ} {src a b:α→Files.Word} (h:Stage O src a) (eq:∀x,a x=b x):Stage O src b:=by
  obtain ⟨r,c,k⟩:=h;exact ⟨r,c,k.congr eq⟩
theorem Stage.real {α:Type} {O:Input→ℕ} {src out:α→Files.Word} (h:Stage O src out):Relative (CountBits.oracle O) src out:=by
  obtain ⟨r,c,k⟩:=h;exact c.after k
theorem Stage.collapse {α:Type} {O:Input→ℕ} {src out:α→Files.Word} (fp:CountFP O) (h:Stage O src out):Prints src out:=by
  obtain ⟨r,c,k⟩:=h;exact (c.simulated (RawCount.bits fp)).then_ (Capped.totalize k)

end Paper7.NativeValueOracle
#print axioms Paper7.NativeValueOracle.Stage.words
#print axioms Paper7.NativeValueOracle.Stage.collapse
