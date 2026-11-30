import Paper7.AlgebraPermissionExposedRankSeed
import Paper7.AlgebraPermissionExposedSourceFlags

/-! Every declared variable rank is materialized on the original
clause file, in one-hot form. Both the initialization and the
complemented declaration tests are part of the fixed program. -/
namespace Paper7.PermissionExposedRankRun
open DefinitionalCNF PermissionIndexedFile PermissionExposedSourceFlags PermissionExposedRankCells
  PermissionExposedRankSeed PermissionExposedCompactRank PermissionExposedUsed CNFCloning
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree CircuitLanguages.Preparation ResidueVerdict

def wide:Term 4:=ResidueVerdict.next X
def zeroA:Term 4:=flags.plus X
def unitA:Term 4:=ResidueVerdict.next zeroA
def usedA:Term 4:=unitA.plus wide
def gridA:Term 4:=usedA.plus X
def ranker:Family 4:=PermissionExposedShiftRun.emit X wide unitA usedA zeroA gridA
def prepare:Family 4:=.seq (put zeroA false) (.seq (unit_ wide unitA) (invert X flags usedA))
def program:Family 4:=.seq PermissionExposedSourceFlags.family (.seq prepare ranker)

theorem prepared (v:Fin 4→ℕ) (m:ℤ→Bool):
    let out:=rows 0 m (prepare.rows v)
    agree (zeroA.eval v) out m ∧ out (zeroA.eval v)=false ∧
    (∀i<wide.eval v,out (unitA.eval v+i:ℕ)=(1:ℕ).testBit i) ∧
    (∀i<X.eval v,out (usedA.eval v+i:ℕ)=!m (flags.eval v+i:ℕ)):=by
  let z:=rows 0 m ((put zeroA false).rows v)
  let u:=rows 0 z ((unit_ wide unitA).rows v)
  obtain ⟨zero_,prior⟩:=constant 0 zeroA v m false m (fun _ _=>rfl)
  obtain ⟨word,old⟩:=bits wide unitA v z
  have d:zeroA.eval v=flags.eval v+X.eval v:=rfl
  have a:unitA.eval v=zeroA.eval v+1:=rfl
  have l:usedA.eval v=unitA.eval v+wide.eval v:=rfl
  obtain ⟨neg,save⟩:=inverted X flags usedA v u (by omega)
  simp only [prepare,Family.rows,rows_append]
  refine ⟨fun i h=>(save _ (by omega)).trans ((old i (by omega)).trans (prior i h)),
    (save _ (by omega)).trans ((old _ (by omega)).trans zero_),?_,?_⟩
  · intro i h;exact (save _ (by omega)).trans (word i h)
  · intro i h;exact (neg i h).trans (congrArg (!·) ((old _ (by omega)).trans (prior _ (by omega))))

theorem computed {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (v:Fin 4→ℕ)
    (dims:v 0=width n F.length ∧ v 1=F.length ∧ v 2=(write F).length ∧ v 3=n):
    let out:=rows 0 (NativeBinary.memory (write F)) (program.rows v)
    (∀i≤n,∀j≤n,out (PermissionExposedShiftMachine.spot (gridA.eval v) (n+1) i j)=decide (j=rank (live F) i)) ∧
    agree (write F).length out (NativeBinary.memory (write F)):=by
  obtain ⟨bb,mm,ll,nn⟩:=dims
  let raw:=NativeBinary.memory (write F);let m:=rows 0 raw (PermissionExposedSourceFlags.family.rows v)
  let s:=rows 0 m (prepare.rows v)
  have f:=PermissionExposedSourceFlags.computed F three v ⟨bb,mm,ll,nn⟩
  obtain ⟨keep,z,word,neg⟩:=prepared v m
  have xv:X.eval v=n:=nn
  have w:wide.eval v=n+1:=by change v 3+1=n+1;rw [nn]
  have d:zeroA.eval v=flags.eval v+X.eval v:=rfl
  have a:unitA.eval v=zeroA.eval v+1:=rfl
  have l:usedA.eval v=unitA.eval v+wide.eval v:=rfl
  have g:gridA.eval v=usedA.eval v+X.eval v:=rfl
  have input:∀i<X.eval v,s (usedA.eval v+i:ℕ)=live F i:=by
    intro i hi;exact (neg i hi).trans (congrArg (!·) (f.2.1 i (hi.trans_eq xv)))
  obtain ⟨safe,all_⟩:=grid_values X wide unitA usedA zeroA gridA v s 1 false (live F)
    (by omega) (by omega) (by omega) word z input
  simp only [program,Family.rows,rows_append]
  constructor
  · intro i ij j h
    have loc:=all_ i (ij.trans_eq xv.symm) j (by rw [w];omega)
    rw [w] at loc;exact loc.trans (one_hot ..)
  · intro i hi
    have bound:=PermissionExposedSourceFlags.limit_value v
    have cap:i<zeroA.eval v:=by
      have e:flags.eval v=limit.eval v+1:=rfl
      rw [←ll] at hi;omega
    exact (safe _ (by omega)).trans ((keep i cap).trans (f.2.2 i hi))

#print axioms computed
end Paper7.PermissionExposedRankRun
