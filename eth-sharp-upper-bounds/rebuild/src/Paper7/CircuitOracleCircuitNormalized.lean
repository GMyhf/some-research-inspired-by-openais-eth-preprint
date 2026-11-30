import Paper7.CircuitOracleCircuitPadPhysical
import Paper7.CircuitOracleCircuitPrefix
import Paper7.CircuitOracleCountOutput
import Paper7.CircuitLanguageCounterPlacement

/-! Direct, ordinary oracle-machine execution on the original gate
bytes. The reconstructed payload and its prescribed padding occupy
the actual query tape at submission. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.CircuitScan
open Preparation CountBank CircuitPad Probes Gates

def tag : Option ℕ→Word | none=>[false] | some j=>true::Fields.natField j
theorem payload (C : Gates.Circuit w) (d : Option ℕ):CircuitScheme.Item.word ⟨w,C,d⟩=tag d++File.write C:=by cases d <;>rfl
def body (a : Exponent) (d : Option ℕ):Piece 14:=
  (CounterLayout.lift room (parser.thenDo (prefixCode (tag d)))).thenDo (.arith (operation a (tag d).length))
def runtime (a : Exponent) (s B w l : ℕ):=readFee s B w+1+prefixFee s l+1+charge a s w l+3

theorem submitted (a : Exponent) (d : Option ℕ) (C : Gates.Circuit w) (r : Raw→Bool) (norm:w≤(File.write C).length):
    let A:=(CircuitScheme.scheme a.ticks).oracle r
    let M:=(body a d).ask
    let x:=Fields.word (File.write C)
    ∃t≤runtime a x.1 (CircuitEncoding.Code.width w C.gates) w (tag d).length,
      let S:=M.execute A 0 (M.initial x) t
      M.command S=.halt ∧ M.readout S=Payload.select d (Nat.card (Gates.Coordinates.Accept C A)):=by
  let I:CircuitScheme.Item:=⟨w,C,d⟩
  let raw_:=File.write C
  let x:=Fields.word raw_
  let part:=tag d
  let s:=raw_.length
  let A:=(CircuitScheme.scheme a.ticks).oracle r
  let B:=CircuitEncoding.Code.width w C.gates
  have dimensions_:=dimensions C A
  have written:=prefix_run part raw_ w A
  have prepared_:=CounterLayout.run (run_join dimensions_ written) room (fun _=>0)
  have init:CounterLayout.data room (fun _=>0) (Data.empty : Data 13)=Data.empty:=by
    change (⟨0,_,[]⟩:Data 14)=⟨0,_,[]⟩;congr 1;funext i;fin_cases i <;>rfl
  rw [init] at prepared_
  obtain ⟨u,hu,z,arithmetic,bytes⟩:=calculated a s w part.length (prepared part raw_)
  have tape:=run_more (run_arith x A s arithmetic) hu
  have complete:=run_join prepared_ tape
  obtain ⟨t,ht,stop,answer⟩:=ask_run complete
  have real_:CircuitScheme.width I.word=w:=by simp [CircuitScheme.width,CircuitScheme.load_item I norm,I]
  have address_:z.out=derived (CircuitScheme.pad a.ticks) I.word:=by
    rw [bytes,derived,CircuitScheme.pad,real_,payload]
    simp only [prepared,part,raw_,CircuitPad.count,s,List.length_append,Nat.add_comm (tag d).length]
    rfl
  have bit:=CircuitScheme.original a.ticks r I norm
  exact ⟨t,ht,stop,answer.trans ((congrArg A address_).trans bit)⟩

end Paper7.CircuitLanguages.Relativized.Counter.CircuitScan
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CircuitScan.submitted


