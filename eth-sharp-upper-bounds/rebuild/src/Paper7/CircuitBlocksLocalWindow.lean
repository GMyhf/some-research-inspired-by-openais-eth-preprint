import Paper7.CircuitBlocksLocalRound
import Paper7.CircuitBlocksLocalIncrement
import Paper7.WordMultiTapeFamilyWindow

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open Source SharedCircuit TruthCNF NativeBinary CircuitEncoding CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat

def shifted (F:Family k) (base:Term k):Family k:=Family.Window.place F Term.var base
def above (a:ℕ) (m:ℤ→Bool):ℤ→Bool:=fun i=>m ((a:ℤ)+i)
theorem above_at (a i:ℕ) (m:ℤ→Bool):above a m i=m (a+i:ℕ):=by simp [above]

theorem shifted_value (F:Family k) (base:Term k) (v:Fin k→ℕ) (m:ℤ→Bool):
    let a:=base.eval v;let out:=rows 0 m ((shifted F base).rows v)
    (∀j:ℕ,out (a+j:ℕ)=rows 0 (above a m) (F.rows v) j) ∧ agree a out m:=by
  have arg:Family.Window.args (Term.var:Fin k→Term k) v=v:=rfl
  have move:=Family.Window.run_exact F Term.var base v m (above (base.eval v) m) (fun i=>(above_at _ i m).symm)
  rw [arg] at move;exact move

theorem tested_window (D N W G K B J row mask:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (O:Owners w g b)
    (p:Program (Gate (Fin w)) g) (j:Fin b) (o:Fin g) (Y:Fin (arity O p j)→Bool) (x:Fin (hidden O p j)→Bool)
    (wi:W.eval v=w) (gs:G.eval v=g) (bs:K.eval v=b) (bw:B.eval v=Code.width w g) (id_:J.eval v=j.val)
    (fit:b≤2^Code.width w g) (source:(sourceFile O p o).length≤N.eval v)
    (rowFit:row.eval v+(w+g)≤N.eval v) (maskFit:mask.eval v+w≤N.eval v)
    (original:∀i,i<(sourceFile O p o).length→m (D.eval v+i:ℕ)=memory (sourceFile O p o) i)
    (ys:∀i:Fin (arity O p j),m (D.eval v+(row.eval v+i.val):ℕ)=Y i)
    (bits:∀i:Fin (hidden O p j),m (D.eval v+(mask.eval v+i.val):ℕ)=x i):
    let F:=testProgram N W G K B J row mask;let flag:=D.eval v+(sites N W G K B).result.eval v
    let out:=rows 0 m ((shifted F D).rows v)
    out flag=verdict O p j o Y x ∧ agree (D.eval v+N.eval v) out m ∧ D.eval v+N.eval v≤flag:=by
  let d:=D.eval v;let src:=above d m;let F:=testProgram N W G K B J row mask
  let out:=rows 0 m ((shifted F D).rows v)
  obtain ⟨move,pre⟩:=shifted_value F D v m
  obtain ⟨answer,stay⟩:=tested N W G K B J row mask v src O p j o Y x wi gs bs bw id_ fit source rowFit maskFit
    (fun i hi=>(above_at d i m).trans (original i hi))
    (fun i=>(above_at d _ m).trans (ys i)) (fun i=>(above_at d _ m).trans (bits i))
  rcases limits N W G K B v w g b wi gs bs bw with ⟨nh,ha,atop,xs,dst,st,la,res,_⟩
  refine ⟨(move _).trans answer,?_,by omega⟩
  intro i hi
  by_cases left:i<d
  · exact pre i left
  · have eq:i=d+(i-d):=by omega
    have idx:i-d<N.eval v:=by change i<d+N.eval v at hi;omega
    calc
      out i=out (d+(i-d):ℕ):=congrArg (fun n:ℕ=>out n) eq
      _=rows 0 src (F.rows v) (i-d:ℕ):=move _
      _=src (i-d:ℕ):=stay _ idx
      _=m i:=(above_at d _ m).trans (congrArg (fun n:ℕ=>m n) eq.symm)

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.tested_window

