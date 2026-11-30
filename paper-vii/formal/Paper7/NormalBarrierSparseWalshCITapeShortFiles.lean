import Paper7.NormalBarrierSparseWalshCITapeDuplexTrace
import Paper7.NativeValueTotalFile
import Paper7.MainUniformLabelNumbers
import Paper7.NativeDfsFileSplit

/-! Total ordinary operations on short binary fields. A promised
polynomial local record transformer extends to a clocked total one;
all uses of this construction below are on a single short record. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.ShortFiles
open NativeDfsControl NativeDfsControl.Files CircuitLanguages ReductionLanguages MainUniform MainUniform.Numbers

theorem extension {α:Type} {s out:α→Word} (h:Computes s out):
    ∃f:Word→Word,Computes id f ∧ ∀x,f (s x)=out x := by
  obtain ⟨D,o,F,A,e,clock,eq_⟩:=NativeValueOracle.Capped.totalize h
  let f:=fun w=>Fields.bits (F (Fields.word w))
  have printer:Prints id f:=⟨D,o,F,A,e,clock,fun w=>(Fields.word_bits (F (Fields.word w))).symm⟩
  exact ⟨f,printer.computes,fun x=>by dsimp [f];rw [eq_ x,Fields.bits_word]⟩

theorem headTail {α:Type} {s:α→Word} {b:α→Bool} {tail:α→Word} (h:Computes s (fun x=>b x::tail x)):
    Computes s (fun x=>[b x]) ∧ Computes s tail := by
  let cut:=splitAt_ (fun x=>[b x]) tail (fun _=>[true]) (fun _=>rfl)
  have whole:Computes s (fun x=>Files.pair [b x] (tail x)):=((constant s [true]).computes.both h).then_ cut.computes
  exact ⟨whole.first,whole.second⟩
theorem length_ {α:Type} {s y:α→Word} (h:Computes s y):N s (fun a=>(y a).length):=
  h.then_ (copy y).length_.computes
theorem empty_ {α:Type} {s y:α→Word} (h:Computes s y):Computes s (fun a=>[(y a).isEmpty]) := by
  apply (equals (length_ h) (const s 0)).congr;intro a;cases y a <;>rfl

theorem front {α:Type} {s y:α→Word} (h:Computes s y):Computes s (fun a=>[(y a).headD false]) := by
  let tail:=fun a=>(y a++[false]).tail
  have full:Computes s (fun a=>(y a).headD false::tail a):=by
    apply (h.append (constant s [false]).computes).congr;intro a;cases e:y a <;> simp [tail,e]
  exact (headTail full).1

theorem tail_ {α:Type} {s y:α→Word} (h:Computes s y):Computes s (fun a=>(y a).tail) := by
  have full:Computes s (fun a=>(y a).headD false::(y a).tail):=by
    apply (Loops.choose (empty_ h) (constant s [false]).computes h).congr;intro a;cases y a <;>rfl
  exact (headTail full).2

end Paper7.NormalBarrier.SparseWalshCI.ShortFiles
#print axioms Paper7.NormalBarrier.SparseWalshCI.ShortFiles.extension

