import Paper7.AlgebraPermissionExposedSourceState

/-! The terminal state of the raw-input program simultaneously
contains every original literal byte and row boundary, plus every
one-hot compact variable rank. -/
namespace Paper7.PermissionExposedRankState
open DefinitionalCNF PermissionIndexedFile PermissionExposedSourceFlags PermissionExposedRankCells
  PermissionExposedRankSeed PermissionExposedRankRun PermissionExposedCompactRank PermissionExposedUsed CNFCloning
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree CircuitLanguages.Preparation ResidueVerdict

theorem retained {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (v:Fin 4→ℕ)
    (dims:v 0=width n F.length ∧ v 1=F.length ∧ v 2=(write F).length ∧ v 3=n):
    let m:=NativeBinary.memory (write F)
    agree (zeroA.eval v) (rows 0 m (program.rows v)) (rows 0 m (PermissionExposedSourceFlags.family.rows v)):=by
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
  obtain ⟨safe,_⟩:=grid_values X wide unitA usedA zeroA gridA v s 1 false (live F)
    (by omega) (by omega) (by omega) word z input
  simp only [program,Family.rows,rows_append]
  intro i hi;exact (safe i (by omega)).trans (keep i hi)

theorem original {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (v:Fin 4→ℕ)
    (dims:v 0=width n F.length ∧ v 1=F.length ∧ v 2=(write F).length ∧ v 3=n):
    let m:=NativeBinary.memory (write F);let out:=rows 0 m (program.rows v)
    PermissionExposedVariableTest.Known F out ∧
    (∀i≤n,∀r≤n,out (PermissionExposedShiftMachine.spot (gridA.eval v) (n+1) i r)=decide (r=rank (live F) i)):=by
  have flags:=PermissionExposedSourceState.known_after F three v dims
  have saved:=retained F three v dims
  have ll:=dims.2.2.1;have mm:=dims.2.1;have z:=limit_value v
  have cap:limit.eval v≤zeroA.eval v:=by change limit.eval v≤limit.eval v+1+X.eval v;omega
  refine ⟨⟨?_,?_⟩,(PermissionExposedRankRun.computed F three v dims).1⟩
  · intro i hi;exact (flags.1 i hi).trans (saved _ (by omega)).symm
  · intro c hc s hs
    have room:=Cuboid.inside (write F).length (F.length+1) 1 ((write F).length+1) c 0 s (by omega) (by decide) (by omega)
    rw [Nat.one_mul] at room
    have top:(write F).length+(F.length+1)*((write F).length+1)≤limit.eval v:=by rw [←ll,←mm];omega
    exact (saved _ (room.trans_le (top.trans cap))).trans (flags.2 c hc s hs)

#print axioms original
end Paper7.PermissionExposedRankState
