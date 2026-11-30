import Paper7.CountingBitRun
import Paper7.CircuitLanguageOrdinaryPrinter

/-! All count bits are read through the actual oracle port and written
as one complete standard binary integer file, with occupied leading
zeroes and a genuinely blank suffix. -/
namespace Paper7.CircuitLanguages.Relativized.CountBits.Driver
open Counter Counter.Streams Preparation

theorem word (m : ℕ) (x : Input) (f : Input→ℕ) (j : ℕ):
    (stack m x (oracle f) j).reverse=BinaryCounter.serial (f x) j:=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    change (stack m x (oracle f) (j+1)).reverse=(f x).testBit j::BinaryCounter.serial (f x) j
    rw [show stack m x (oracle f) (j+1)=stack m x (oracle f) j++[oracle f (address x j)] by
      simp only [stack,List.range_succ,List.map_append,List.map_cons,List.map_nil],
      List.reverse_append,answered,←ih]
    rfl

theorem complete (m : ℕ) (x : Input) (f : Input→ℕ) (fit : f x<2^((x.1+2)^m+1)):
    ∃t≤fee m x,let C:=(machine m).execute (oracle f) 0 ((machine m).initial x) t
      (machine m).command C=.halt ∧ C.head (Fin.last (Streams.T 13))=((x.1+2)^m+1:ℕ) ∧
      ∀z b,C.tape (Fin.last (Streams.T 13)) z b=
        RawWriter.sourceCell (Fields.word (CircuitEncoding.Code.field ((x.1+2)^m+1) (f x))) z b:=by
  let T:=(x.1+2)^m
  let s:=stack m x (oracle f) (T+1)
  obtain ⟨t,ht,halt,path⟩:=actual m x (oracle f)
  have size : s.length=T+1:=by simp only [s,stack,List.length_map,List.length_range]
  have bits : s.reverse=CircuitEncoding.Code.field (T+1) (f x):=
    (word m x f (T+1)).trans (BinaryCounter.field (f x) (T+1) fit)
  refine ⟨t,ht,halt,?_,?_⟩
  · rw [path]
    change extend _ (s.length:ℤ) (Fin.last _)=((T+1:ℕ):ℤ)
    rw [outside,size]
  · intro z b;rw [path]
    change extend _ (outTape s) (Fin.last _) z b=_
    rw [outside]
    have cells:=Preparation.output_cells s.reverse z b
    rw [List.reverse_reverse,bits] at cells
    exact cells

#print axioms complete
end Paper7.CircuitLanguages.Relativized.CountBits.Driver
