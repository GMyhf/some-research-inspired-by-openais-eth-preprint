import Paper7.CircuitOracleCircuitDimensions
import Paper7.CircuitLanguageDecoderTape
import Paper7.CircuitLanguageExplicitLayout

/-! The ordinary C1 file holds w in a binary header. Read that field,
return the head to the original first bit, print the w unary declaration
and copy the full file unchanged, including all six-bit gate tags. -/
namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Listings
open Relativized Relativized.Counter Counter.CountBank WordSimulation.MultiTape CounterCode CounterCode.Stmt ReductionLanguages CircuitEncoding.Code
def code_:Piece 13:=(((WidthReader.parser.thenDo (.ofCode CircuitScan.leftward)).thenDo (.arith (emitUnary 10 true))).thenDo (.write [false])).thenDo (.ofCode (scan some (fun _=>false)))
def price (B w s : ℕ):=WidthReader.price w B+1+(2*B+1+2)+1+(3*w+1)+1+2+1+s

theorem copied (c : CircuitEncoding.Circuit (Fin w)) (A : Word→Bool):
    let xs:=write c;let B:=width w c.gates
    ∃d,Runs code_ (Fields.word xs) A Data.empty d (price B w xs.length) ∧ d.word=ExplicitFile.word c:=by
  let xs:=write c
  let B:=width w c.gates
  let x:=Fields.word xs
  let p:=2*B+1
  let rest:=field B c.gates++(block B c.table++field B (address c.output))
  have shape:xs=Fields.unary B++(field B w++rest):=by simp only [xs,write,B,Fields.unary,rest,List.append_assoc]
  have read_:=CircuitScan.field_read B w rest A (by have:=room w c.gates;unfold B;omega)
  rw [←shape] at read_
  let e:=WidthReader.data p w 0
  have len:p≤x.1:=by
    change 2*B+1≤xs.length;rw [shape];simp only [Fields.unary,List.length_append,List.length_replicate,List.length_singleton,field_length];omega
  have back:=CircuitScan.returned e x A p rfl len
  let s:Store Bool 13:=⟨e.regs,[]⟩
  let end_:= {s.set 10 0 with out:=s.out++List.replicate (s.reg 10) true}
  have amount:s.reg 10=w:=rfl
  have next:=run_arith x A (0:ℤ) (emitted s 10 true)
  have write_:Runs (.arith (emitUnary 10 true)) x A {e with cursor:=0} ⟨0,end_.reg,end_.out⟩ (3*w+1):=by rw [←amount];exact next
  let d:Data 13:=⟨0,end_.reg,end_.out⟩
  have sep:=run_write [false] x A d
  let q:Data 13:={d with word:=d.word++[false]}
  have half:=scan_end x A some (fun _:Fin 13=>false) q rfl
  have scan_:Runs (.ofCode (scan some (fun _:Fin 13=>false))) x A q _ x.1:=⟨(0:Fin 1),half⟩
  have path:=run_join (run_join (run_join (run_join read_ back) write_) sep) scan_
  refine ⟨_,path,?_⟩
  change (q.word++(sourceWord x).filterMap some)=_
  rw [List.filterMap_some,show sourceWord x=xs from Fields.bits_word xs]
  rfl

def machine:=warm code_
def out:Fin machine.k:=Counter.port 13
theorem listed (c : CircuitEncoding.Circuit (Fin w)):let x:=Fields.word (write c)
    Decoder.At machine out x (Fields.word (ExplicitFile.word c)) (100*(x.1+w+2)^2):=by
  let x:=Fields.word (write c)
  let B:=width w c.gates
  obtain ⟨d,path,word⟩:=copied c (fun _=>false)
  obtain ⟨t,ht,stop,zero,cells⟩:=warmed path
  rw [word] at ht cells
  have size_: (ExplicitFile.word c).length=w+1+x.1:=by simp [ExplicitFile.word,Fields.unary,x,Fields.word];omega
  have Bsmall:B≤x.1:=by change B≤(write c).length;rw [CircuitEncoding.Code.size];unfold B;omega
  have cost:B*(10*w+5+2)≤(x.1+w+2)*(10*(x.1+w+2)+7):=Nat.mul_le_mul (by omega) (by omega)
  rw [size_] at ht
  change t≤price B w x.1+(w+1+x.1)+4 at ht
  unfold price WidthReader.price at ht
  refine ⟨t,?_,stop,zero,cells⟩;nlinarith

end Paper7.CircuitLanguages.Preparation.CountCompiler.Listings
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Listings.listed
