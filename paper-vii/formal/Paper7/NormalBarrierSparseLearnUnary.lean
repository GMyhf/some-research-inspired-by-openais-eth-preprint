import Paper7.NormalBarrierSparseLearnInputSpan
import Paper7.CircuitLanguageExactWidthListings

namespace Paper7.NormalBarrier.SparseLearner.Loader
open CircuitLanguages CircuitLanguages.Preparation Relativized Relativized.Counter Counter.CountBank
open WordSimulation.MultiTape CounterCode CounterCode.Stmt ReductionLanguages NativeDfsControl.Files
def unaryCode:Piece 13:=WidthReader.parser.thenDo (.arith (emitUnary 10 true))
def unaryMachine:=warm unaryCode
def unaryPort:Fin unaryMachine.k:=Counter.port 13

theorem expanded (t:ℕ):Decoder.At unaryMachine unaryPort (Fields.word (digits t)) (Fields.word (tally t))
    (100*(t+(SparseBudget.bits t).length+2)^2):=by
  let a:=SparseBudget.bits t;let p:=2*a.length+1;let x:=Fields.word (digits t);let A:=fun _:List Bool=>false
  have hdr:=WidthReader.computed t [] A
  have shape:Tagged.pairWord (BinaryLength.digits t) []=digits t:=by
    simp only [Tagged.pairWord,List.append_nil];rfl
  dsimp only at hdr
  rw [shape] at hdr
  let e:=WidthReader.data p t 0
  let s:Store Bool 13:=⟨e.regs,[]⟩
  let end_:= {s.set 10 0 with out:=s.out++List.replicate (s.reg 10) true}
  have amount:s.reg 10=t:=rfl
  have sub:=run_arith x A (p:ℤ) (WordSimulation.MultiTape.CounterCode.Stmt.emitted s 10 true)
  have write_:Runs (.arith (emitUnary 10 true)) x A e ⟨p,end_.reg,end_.out⟩ (3*t+1):=by rw [←amount];exact sub
  have path:=run_join hdr write_
  obtain ⟨u,clock,stop,zero,cells⟩:=warmed path
  have w:end_.out=tally t:=rfl
  change u≤(WidthReader.price t a.length+1+(3*t+1))+end_.out.length+4 at clock
  change ∀z b, _=Relativized.RawWriter.sourceCell (Fields.word end_.out) z b at cells
  rw [w] at cells clock
  have len:(tally t).length=t:=List.length_replicate
  rw [len] at clock
  have bound:a.length*(10*t+5+2)≤(t+a.length+2)*(10*(t+a.length+2)+7):=Nat.mul_le_mul (by omega) (by omega)
  unfold WidthReader.price at clock
  refine ⟨u,?_,stop,zero,cells⟩
  change u≤100*(t+a.length+2)^2;nlinarith

end Paper7.NormalBarrier.SparseLearner.Loader
#print axioms Paper7.NormalBarrier.SparseLearner.Loader.expanded
