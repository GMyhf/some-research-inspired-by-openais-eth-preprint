import Paper7.CircuitOracleCircuitRuntime
import Paper7.CircuitLanguagePaddingScans

/-! Skip the length-delimited binary digit index while retaining the
entire original payload for the subsequent address copy. Decode the
circuit width immediately after the variable-length index field. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.CircuitScan
open Preparation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode

def skipDigit:Piece 13:=(Piece.ofCode WidthReader.readHead).thenDo (.ofCode (Padded.readPrefix 12 false))

theorem blank (p : ℕ):WidthReader.data p 0 0=⟨p,fun _=>0,[]⟩:=by
  unfold WidthReader.data
  congr 1;funext j;simp [WidthReader.regs]
theorem opened_at (l v x : Word) (A : Word→Bool):
    Runs (.ofCode WidthReader.readHead) (Fields.word (l++(Fields.unary v.length++(v++x)))) A
      (WidthReader.data l.length 0 0) (WidthReader.data (l.length+v.length+1) 0 v.length) (v.length+1):=by
  refine ⟨(1:Fin 2),v.length+1,le_rfl,?_,rfl⟩
  simpa only [Fields.unary,List.append_assoc,List.singleton_append,Nat.zero_add] using WidthReader.header l (v++x) A v.length 0

theorem skipped (j : ℕ) (xs : Word) (A : Word→Bool):
    Runs skipDigit (Fields.word (Fields.natField j++xs)) A Data.empty
      (WidthReader.data (Fields.natField j).length 0 0) ((Fields.natField j).length+1):=by
  let v:=CircuitEncoding.Code.field (Fields.width j) j
  let h:=Fields.unary v.length
  let s:CountBank.Wide:=⟨WidthReader.regs 0 v.length,[]⟩
  have size:v.length=Fields.width j:=CircuitEncoding.Code.field_length ..
  have first:=WidthReader.opened v xs A
  have tail:=Padded.prefix_run s 12 false h v xs [] A (by simp +decide [s,WidthReader.regs])
  have len:h.length=v.length+1:=by simp [h,Fields.unary]
  have veq:(s.set 12 0).reg=WidthReader.regs 0 0:=by funext i;fin_cases i <;>rfl
  simp only [len,Padded.retain,Bool.false_eq_true,if_false,List.append_nil,veq] at tail
  have both:=run_join first tail
  simpa only [skipDigit,Tagged.pairWord,h,v,size,Fields.natField,List.append_assoc,List.length_append,
    Fields.unary,List.length_replicate,List.length_singleton,CircuitEncoding.Code.field_length,Nat.add_assoc,Nat.add_comm 1] using both

theorem field_at (l : Word) (B w : ℕ) (rest : Word) (A : Word→Bool) (fit:w<2^B):
    Runs WidthReader.parser (Fields.word (l++(Fields.unary B++(CircuitEncoding.Code.field B w++rest)))) A
      (WidthReader.data l.length 0 0) (WidthReader.data (l.length+(2*B+1)) w 0) (WidthReader.price w B):=by
  let v:=CircuitEncoding.Code.field B w
  have size:v.length=B:=CircuitEncoding.Code.field_length ..
  have fst:=opened_at l v rest A
  have snd:=WidthReader.loop (l++Fields.unary v.length) v rest A
  have len:(l++Fields.unary v.length).length=l.length+v.length+1:=by simp [Fields.unary,Nat.add_assoc]
  rw [len,field_number B w fit] at snd
  simp only [List.append_assoc] at snd
  have full:=run_join fst snd
  simpa only [WidthReader.parser,WidthReader.price,size,show l.length+B+1+B=l.length+(2*B+1) by omega] using full
end Paper7.CircuitLanguages.Relativized.Counter.CircuitScan
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CircuitScan.skipped
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CircuitScan.field_at
