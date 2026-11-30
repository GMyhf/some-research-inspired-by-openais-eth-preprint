import Paper7.DNNFExplicitCounterRows

set_option exponentiation.threshold 1024

namespace Paper7.DNNF.Explicit.CounterBank
open WordSimulation.MultiTape.CounterCode Stmt

def startStore (N : ℕ) (out : List Token) : Store Token 12 :=
  ⟨fun i=>if i=0 then N else 0,out⟩

def graphProgram : Stmt Token 12 :=
  .seq (copyAdd 0 11 8) (.seq (.dec 11) (.seq (copyAdd 0 3 8) outerProgram))

theorem graph_run (N : ℕ) (out : List Token) :
    ∃c,c≤1024*(N+1)^4 ∧ Does graphProgram (startStore N out) c
      (bank ⟨N,N,0,0,0⟩ 0 0 0 (out++graphCode N)) := by
  let S:=startStore N out
  let A:=S.set 11 N
  let B:=bank ⟨N,0,0,0,0⟩ 0 0 0 out
  let C:=bank ⟨N,0,0,N,0⟩ 0 0 0 out
  have first:Does (copyAdd 0 11 8) S (7*N+2) A:=by
    simpa [S,A,startStore] using copied S 0 11 8 (by decide) (by decide) (by decide) rfl
  have second:Does (.dec 11) A 1 B:=by
    convert Does.dec A 11 using 1
    ext j
    · fin_cases j <;> simp [A,B,S,startStore,bank,Store.set,update]
    · rfl
  have third:Does (copyAdd 0 3 8) B (7*N+2) C:=by
    convert copied B 0 3 8 (by decide) (by decide) (by decide) rfl using 1
    ext j
    · fin_cases j <;> simp [B,C,bank,Store.set,update]
    · rfl
  obtain ⟨c,bound,last⟩:=outer_run N out
  refine ⟨7*N+2+(1+(7*N+2+c)),?_,Does.seq first (Does.seq second (Does.seq third last))⟩
  nlinarith [Nat.zero_le (N^2),Nat.zero_le (N^3),Nat.zero_le (N^4)]

def digits (s : Token) : Fin 2→Bool := match s with
  | none=>fun _=>false
  | some b=>![b,true]

def controller := target graphProgram (b:=1) digits none
def program := stream (Z:=Token) graphProgram
def machine := WordSimulation.MultiTape.CounterCode.machine controller program

def initial (N : ℕ) := frame controller program ((startStore N []).atPC (label graphProgram 0))
def final (N : ℕ) :=
  frame controller program ((bank ⟨N,N,0,0,0⟩ 0 0 0 (graphCode N)).atPC (label graphProgram graphProgram.size))

theorem ordinary_graph (N : ℕ) :
    ∃c,c≤1024*(N+1)^4 ∧ WordSimulation.MultiTape.run machine (initial N) c=final N ∧
      machine.table[WordSimulation.MultiTape.code (WordSimulation.MultiTape.read (final N))]=none := by
  obtain ⟨c,bound,actual⟩:=graph_run N []
  have result:=ordinary (b:=1) digits none actual
  refine ⟨c,bound,?_,?_⟩
  · simpa only [machine,initial,final,controller,program,List.nil_append] using result.1
  · have eq:WordSimulation.MultiTape.run machine (initial N) c=final N:=by
      simpa only [machine,initial,final,controller,program,List.nil_append] using result.1
    simpa only [←eq,machine,initial,controller,program] using result.2

theorem final_output (N : ℕ) (z : ℤ) (h : Fin 2) :
    (final N).tape (Fin.last 12) z h=digits (WordSimulation.MultiTape.Streaming.sym none (graphCode N) z) h := by
  simp only [final,frame,WordSimulation.MultiTape.Cursors.frame,Fin.lastCases_last]
  rfl

#print axioms graph_run
#print axioms ordinary_graph
#print axioms final_output
end Paper7.DNNF.Explicit.CounterBank
