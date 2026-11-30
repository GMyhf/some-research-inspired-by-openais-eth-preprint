import Paper7.CircuitLanguageExactWidthListings
import Paper7.QuadraticVerifierPhysicalGateOriginal

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Preparation.CountCompiler
open Relativized Relativized.Counter Counter.CountBank WordSimulation.MultiTape CounterCode CounterCode.Stmt ReductionLanguages CircuitEncoding.Code

theorem prefix_read (B w : ℕ) (xs rest : Word) (A : Word→Bool) (small : w<2^B) (shape : xs=Fields.unary B++(field B w++rest)):
    ∃d,Runs Listings.code_ (Fields.word xs) A Data.empty d (Listings.price B w xs.length) ∧ d.word=Fields.unary w++xs:=by
  let x:=Fields.word xs;let p:=2*B+1
  have read_:=CircuitScan.field_read B w rest A small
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
  have scan_:Runs (.ofCode (Counter.scan some (fun _:Fin 13=>false))) x A q _ x.1:=⟨(0:Fin 1),half⟩
  have path:=run_join (run_join (run_join (run_join read_ back) write_) sep) scan_
  refine ⟨_,path,?_⟩
  change (q.word++(sourceWord x).filterMap some)=_
  rw [List.filterMap_some,show sourceWord x=xs from Fields.bits_word xs]
  rfl
def listedFile (s : Source w g):=Fields.unary w++file s.program s.output s.cut
theorem listed_source (s : Source w g):let xs:=file s.program s.output s.cut;let x:=Fields.word xs
    Decoder.At Listings.machine Listings.out x (Fields.word (listedFile s)) (100*(x.1+w+2)^2):=by
  let xs:=file s.program s.output s.cut;let x:=Fields.word xs;let B:=width w g
  let c:=circuit s.program s.output
  let rest:=field B g++(block B c.table++(field B (address c.output)++fields B (name s.cut) (SelectedIndex.count s.cut)))
  have source:xs=Fields.unary B++(field B w++rest):=by simp only [xs,file,circuit,write,c,rest,B,Fields.unary,List.append_assoc]
  have fit:w<2^B:=by have:=room w g;unfold B;omega
  obtain ⟨d,path,word⟩:=prefix_read B w xs rest (fun _=>false) fit source
  obtain ⟨t,ht,stop_,zero_,cells_⟩:=warmed path
  rw [word] at ht cells_
  have len:(Fields.unary w++xs).length=w+1+x.1:=by simp [Fields.unary,x,Fields.word];omega
  have b:B≤x.1:=by change B≤xs.length;rw [source];simp [Fields.unary]
  have cost:B*(10*w+5+2)≤(x.1+w+2)*(10*(x.1+w+2)+7):=Nat.mul_le_mul (by omega) (by omega)
  rw [len] at ht;change t≤Listings.price B w x.1+(w+1+x.1)+4 at ht;unfold Listings.price WidthReader.price at ht
  exact ⟨t,by nlinarith,stop_,zero_,cells_⟩

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.listed_source
