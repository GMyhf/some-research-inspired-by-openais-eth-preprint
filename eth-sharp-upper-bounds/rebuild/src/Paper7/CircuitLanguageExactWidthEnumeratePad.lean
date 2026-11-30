import Paper7.CircuitLanguageExactWidthUnlist
import Paper7.CircuitOracleCounterExponential
import Paper7.CircuitOracleCountBank

/-! Physical expansion budget for exhaustive assignments. The unary
primary listing supplies the true exponent. The tape program doubles a
counter once per listed input and writes all 2^w cells. -/
namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust
open ReductionLanguages Relativized Relativized.Counter WordSimulation.MultiTape CounterCode CounterCode.Stmt

def seed : Stmt Bool 13:=(move 12 2).seq (.inc 6)
def work : Stmt Bool 13:=seed.seq (CountBank.lift ExpCounter.code)
def program : Piece 13:=(Piece.ofCode WidthReader.readHead).thenDo (.arith work)
def device:=warm program
def port_:Fin device.k:=Counter.port 13
def buffer (w : ℕ):=List.replicate (2^w) false

theorem seeded (w : ℕ):let s:Store Bool 13:=⟨WidthReader.regs 0 w,[]⟩
    Does seed s (3*w+2) (CountBank.bank 0 0 0 (ExpCounter.frame (CountBank.empty []) w 1)):=by
  let s:Store Bool 13:=⟨WidthReader.regs 0 w,[]⟩
  let p:=(s.set 12 0).set 2 (s.reg 2+s.reg 12)
  have move_:Does (move 12 2) s (3*w+1) p:=moved s _ _ (by decide)
  have inc_:Does (.inc 6) p 1 (p.set 6 (p.reg 6+1)):=Does.inc ..
  have eq:p.set 6 (p.reg 6+1)=CountBank.bank 0 0 0 (ExpCounter.frame (CountBank.empty []) w 1):=by
    apply Store.extensional
    · intro i;fin_cases i <;>simp +decide [p,s,WidthReader.regs,Store.set,update,CountBank.bank,CountBank.layout,
        WordSimulation.MultiTape.Placement.Layout.prefix,CounterCode.Stmt.Placement.fill,CountBank.outer,ExpCounter.frame,CountBank.empty]
    · rfl
  rw [←eq];change Does ((move 12 2).seq (.inc 6)) s ((3*w+1)+1) _
  exact Does.seq move_ inc_

theorem expanded (w : ℕ):∃t≤3*w+2+((10*2^w+5)*w+2+3*2^w),∃s:Store Bool 13,
    Does work ⟨WidthReader.regs 0 w,[]⟩ t s ∧ s.out=buffer w:=by
  obtain ⟨t,ht,exec⟩:=ExpCounter.written (CountBank.empty []) w
  exact ⟨3*w+2+t,Nat.add_le_add_left ht _,_,Does.seq (seeded w) (CountBank.placed exec 0 0 0),rfl⟩

theorem printed (w : ℕ) (tail : Word):let x:=Fields.word (Fields.unary w++tail)
    Decoder.At device port_ x (Fields.word (buffer w)) (30*(2^w+w+2)^2):=by
  let A:Word→Bool:=fun _=>false
  let x:=Fields.word (Fields.unary w++tail)
  let d:=WidthReader.data (w+1) 0 w
  have init:WidthReader.data 0 0 0=Data.empty:=by unfold WidthReader.data Data.empty;congr 1;funext j;simp [WidthReader.regs]
  have first:Runs (.ofCode WidthReader.readHead) x A Data.empty d (w+1):=by
    refine ⟨(1:Fin 2),w+1,le_rfl,?_,rfl⟩
    simpa only [List.nil_append,List.length_nil,Nat.zero_add,init,x,Fields.unary,List.append_assoc,List.singleton_append,d] using
      WidthReader.header [] tail A w 0
  obtain ⟨t,ht,s,step_,word⟩:=expanded w
  have last:=run_arith x A (w+1:ℕ) step_
  have path:=run_join first last
  obtain ⟨τ,clock,stop,home,file⟩:=warmed path
  change τ≤w+1+1+t+s.out.length+4 at clock
  rw [word] at clock file
  have size_:(buffer w).length=2^w:=List.length_replicate
  rw [size_] at clock
  refine ⟨τ,?_,stop,home,file⟩
  have non:0≤(2^w:ℕ)*w:=Nat.zero_le _
  nlinarith [Nat.zero_le ((2^w:ℕ)^2),Nat.zero_le (w^2)]

end Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust.printed

