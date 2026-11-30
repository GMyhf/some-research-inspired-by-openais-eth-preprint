import Paper7.WilliamsLexAddress
import Paper7.NativeDfsFileBounds
import Paper7.NativeValueCountAddresses

noncomputable section
namespace Paper7.WilliamsLex
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers ReductionLanguages CircuitEncoding
open CircuitLanguages CircuitLanguages.Preparation CountCompiler
theorem listed_table {α:Type} {s:α→Files.Word} (V:Verifier) (w:α→ℕ) (u:(x:α)→Fin (2^w x)→Bool)
    (width:N s w) (data_:Computes s (fun x=>List.ofFn (u x))):
    Computes s (fun x=>ExplicitFile.word (ExactWidth.instance_ V (CircuitLanguages.Fields.word (List.ofFn (u x))) (w x))):=by
  let req:=fun x=>CircuitLanguages.Fields.natField (w x)++List.ofFn (u x)
  have make:Computes s req:=(NativeValueOracle.numbered (NativeValueOracle.Capped.totalize width)).computes.append data_
  obtain ⟨D,o,A,e,compile⟩:=ExactWidth.compiled V
  apply make.then_
  refine ⟨D,o,A*2^e,e,?_⟩;intro x
  let I:=CircuitLanguages.Fields.word (List.ofFn (u x))
  obtain ⟨t,ht,ok⟩:=(compile I (w x)).1
  have a:(List.ofFn (u x)).length=2^w x:=List.length_ofFn
  have enough:w x≤2^w x:=Nat.lt_two_pow_self.le
  have len:2^w x≤(req x).length:=by simp only [req,List.length_append,List.length_ofFn];omega
  have sum_:I.1+w x+2≤2*((req x).length+1):=by change (List.ofFn (u x)).length+w x+2≤_;omega
  have cap:=ht.trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left sum_ e))
  rw [mul_pow,←Nat.mul_assoc] at cap
  have src:ExactWidth.request I (w x)=CircuitLanguages.Fields.word (req x):=by unfold ExactWidth.request;rw [CircuitLanguages.Fields.bits_word]
  rw [src] at ok
  exact ⟨t,cap,space_mono (FileCall.from_clock _ _ _ _ _ ok) cap⟩
theorem split_file {α:Type} {s b:α→Files.Word} {n:α→ℕ} (idx:N s n) (data_:Computes s b):
    Computes s (fun x=>Files.pair ((b x).take (n x)) ((b x).drop (n x))):=by
  have len:N s (fun x=>(b x).length):=(NativeValueOracle.Capped.totalize data_).length_.computes
  have cap:N s (fun x=>min (n x) (b x).length):=by
    apply (chooseN (lt_ idx len) idx len).congr;intro x
    simp only [decide_eq_true_eq];split <;>rename_i h
    · rw [min_eq_left h.le]
    · rw [min_eq_right (Nat.le_of_not_gt h)]
  have src:=cap.both data_
  apply src.then_
  have split:=splitAt_ (fun x=>(b x).take (n x)) (fun x=>(b x).drop (n x)) (fun x=>tally (min (n x) (b x).length))
      (fun x=>by simp [tally])
  simpa only [List.take_append_drop] using split.computes
end Paper7.WilliamsLex
#print axioms Paper7.WilliamsLex.listed_table
#print axioms Paper7.WilliamsLex.split_file
