import Paper7.CircuitLanguageDecoderFields
import Paper7.CircuitLanguagePaddingShape
import Paper7.CircuitLanguagePaddingScans
import Paper7.CircuitLanguageCounterPlacement
import Paper7.WordMultiTapeCounterOutputRebase

/-! Prepare a raw hidden-row query on the actual paired input. The
header is copied while measuring its real length. A charged integer
root search determines exactly how many witness cells to submit. -/
namespace Paper7.CircuitLanguages.Relativized.Complexity.Hidden
open Preparation Counter CountBank WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def lead (q : Word):=Fields.unary q.length++q
def src (q y : Word):=Fields.word (lead q++y)
def acquired (n : ℕ) (o : Word):Wide:=⟨fun i=>if i=5 then n else 0,o⟩
def header : Piece 13:=(Piece.write [false]).thenDo (CounterLayout.lift layout (.ofCode (Decoder.FieldsPass.code true)))
def roots (k : ℕ):Piece 13:=(Piece.arith (move 5 11)).thenDo (.arith (Padded.rootStart k))
def body (k : ℕ) := ((header.thenDo (roots k)).thenDo (.ofCode (Padded.readPrefix 10 true))).thenDo (.ofCode Padded.inspect)
def fee (k n y : ℕ):=2+1+(2*n+2)+1+(3*n+1+1+Padded.rootFee n k)+1+y+1+y

theorem heading (q y : Word) (A : Word→Bool):
    Runs header (src q y) A Data.empty ⟨(lead q).length,(acquired q.length []).reg,false::lead q⟩ (2+1+(2*q.length+2)):=by
  have parser:=CounterLayout.run (Decoder.FieldsPass.passed true [] q y [false] 0 A) layout (fun _=>0)
  have start_:CounterLayout.data layout (fun _=>0) (⟨(([]:Word).length:ℤ),(WitnessLength.clean 0 0 0 0 0 [false]).reg,[false]⟩:Data 10)=
      {Data.empty with word:=[false]}:=by
    change (⟨0,_,[false]⟩:Data 13)=⟨0,_,[false]⟩;congr 1;funext i;fin_cases i <;>rfl
  have end_ : CounterLayout.data layout (fun _=>0) (⟨(lead q).length,(WitnessLength.clean 0 0 0 q.length 0 []).reg,false::lead q⟩:Data 10)=
      ⟨(lead q).length,(acquired q.length []).reg,false::lead q⟩:=by
    change (⟨_,_,_⟩:Data 13)=⟨_,_,_⟩;congr 1;funext i;fin_cases i <;>rfl
  simp only [List.nil_append,Decoder.FieldsPass.plus,Decoder.FieldsPass.copied,if_true,Nat.zero_add,List.singleton_append] at parser
  change Runs _ (src q y) A _ _ _ at parser
  rw [start_] at parser
  unfold lead at end_
  rw [end_] at parser
  exact run_join (run_write [false] (src q y) A Data.empty) parser

theorem rooted (k n : ℕ) (o : Word) (x : ReductionLanguages.Input) (p : ℤ) (A : Word→Bool):
    Runs (roots k) x A ⟨p,(acquired n []).reg,o⟩ ⟨p,(bank n (Fields.root k n) 0 (empty o)).reg,o⟩
      (3*n+1+1+Padded.rootFee n k):=by
  let s:=acquired n o
  have tr:=moved s (5:Fin 13) 11 (by decide)
  have eq:(s.set 5 0).set 11 (s.reg 11+s.reg 5)=bank n 0 0 (empty o):=by
    apply Store.extensional
    · intro i;fin_cases i <;>simp +decide [s,acquired,Store.set,update,bank,empty,outer,Placement.fill,layout,WordSimulation.MultiTape.Placement.Layout.prefix]
    · rfl
  rw [eq] at tr
  obtain ⟨t,ht,path⟩:=Padded.root_run n k
  obtain ⟨extra,bytes,_,rebased⟩:=path.rebase
  have none_:extra=[]:=by simpa using bytes.symm
  have physical:=rebased o
  rw [none_,List.append_nil] at physical
  exact run_join (run_arith x A p tr) (run_more (run_arith x A p physical) ht)

theorem scanned (k : ℕ) (q w tail : Word) (A : Word→Bool) (width : w.length=Fields.root k q.length):
    ∃s : Data 13,Runs (body k) (src q (w++tail)) A Data.empty s (fee k q.length (w++tail).length) ∧
      s.word=raw q w ∧ s.regs 6=tail.count true:=by
  let h:=lead q
  let o:=false::h
  let z:=bank q.length (Fields.root k q.length) 0 (empty o)
  let e:=z.set 10 0
  have p:=heading q (w++tail) A
  have rr:=rooted k q.length o (src q (w++tail)) h.length A
  have v:=Padded.prefix_run z 10 true h w tail o A (show z.reg 10=w.length from width.symm)
  have end_:=Padded.suffix_run e (h++w) tail (o++w) A
  rw [List.append_assoc] at end_
  simp only [Padded.retain,if_true] at v
  have together_:=run_join (run_join (run_join p rr) v) end_
  refine ⟨_,run_more together_ ?_,?_,?_⟩
  · change _≤fee k q.length (w++tail).length
    simp only [fee,List.length_append];omega
  · change (false::lead q)++w=raw q w
    simp only [lead,raw,Relativized.header,List.cons_append,List.append_assoc]
  · change ((e.set 6 (e.reg 6+tail.count true)).reg 6)=_
    simp +decide [e,z,Store.set,update,bank,empty,outer,Placement.fill,layout,WordSimulation.MultiTape.Placement.Layout.prefix]
end Paper7.CircuitLanguages.Relativized.Complexity.Hidden
#print axioms Paper7.CircuitLanguages.Relativized.Complexity.Hidden.scanned


