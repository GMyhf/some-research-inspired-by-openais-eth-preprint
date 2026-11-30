import Paper7.CircuitOraclePhysicalPlacement
import Paper7.CircuitLanguageOrdinaryPrinter

/-! Sequentially hand the unchanged physical tapes from an ordinary
preparer to an arbitrary deterministic oracle machine. The switch is
one local transition. Only the callee's actual asks submit a query. -/
namespace Paper7.CircuitLanguages.Relativized.Handoff
open WordSimulation.MultiTape Preparation Sequential

def localCommand : Option (Action q k 2)→Command q k
  | none=>.halt
  | some a=>.localOp a

def entry (L : WordSimulation.MultiTape.Machine q k 2) (R : Relativized.Machine r k)
    (v : Query (q+r+1) k 2→Bool) : Command (q+r+1) k :=
  if v (.inl (Fin.last (q+r))) then
    Placed.mapped (fun t=>⟨registers true (fun i=>v (.inl (leftRef i))) t.register,t.write,t.move⟩)
      R.table[WordSimulation.MultiTape.code (rightQuery v)]
  else localCommand (Sequential.command L (erase R) R.control v)

def machine (L : WordSimulation.MultiTape.Machine q k 2) (lc : Fin q→Bool) (R : Relativized.Machine r k) :
    Relativized.Machine (q+r+1) k :=
  ⟨Vector.ofFn (fun i=>entry L R (decodeKey i)),R.port,R.separate,registers false lc (fun _=>false),rightRef R.accept⟩

theorem fetch (L : WordSimulation.MultiTape.Machine q k 2) (lc : Fin q→Bool) (R : Relativized.Machine r k)
    (C : Config (q+r+1) k 2) : (machine L lc R).command C=entry L R (read C) := by
  change (Vector.ofFn _)[(WordSimulation.MultiTape.code (read C)).val]=_
  rw [Vector.getElem_ofFn,decode_code]

theorem left_tick (L : WordSimulation.MultiTape.Machine q k 2) (lc : Fin q→Bool) (R : Relativized.Machine r k)
    (A : Word→Bool) (t : ℕ) (b : Fin r→Bool) (C : Config q k 2) :
    (machine L lc R).tick A t (leftState b C)=WordSimulation.MultiTape.step (Sequential.machine L (erase R) R.control) (leftState b C) := by
  let J := Sequential.machine L (erase R) R.control
  let Z := leftState b C
  have mark : read Z (.inl (Fin.last (q+r)))=false := by simp [Z,WordSimulation.MultiTape.read,leftState]
  rw [Machine.tick,fetch,entry,mark]
  simp only [Bool.false_eq_true,↓reduceIte]
  cases H : Sequential.command L (erase R) R.control (read Z) with
  | none=>
    have stopped : J.table[WordSimulation.MultiTape.code (read Z)]=none := (Sequential.fetched ..).trans H
    exact (halted J Z stopped).symm
  | some a=>
    have next : J.table[WordSimulation.MultiTape.code (read Z)]=some a := (Sequential.fetched ..).trans H
    change applyAction a Z=WordSimulation.MultiTape.step J Z
    unfold WordSimulation.MultiTape.step result
    rw [next]
    rfl

theorem right_cmd (L : WordSimulation.MultiTape.Machine q k 2) (lc : Fin q→Bool) (R : Relativized.Machine r k)
    (a : Fin q→Bool) (C : Config r k 2) : (machine L lc R).command (rightState a C)=
      Placed.mapped (fun t=>⟨registers true a t.register,t.write,t.move⟩) (R.command C) := by
  rw [fetch,entry,show read (rightState a C) (.inl (Fin.last (q+r)))=true by simp [WordSimulation.MultiTape.read,rightState]]
  simp only [↓reduceIte,query_right]
  simp [WordSimulation.MultiTape.read,rightState,Machine.command]

theorem right_scan (L : WordSimulation.MultiTape.Machine q k 2) (lc : Fin q→Bool) (R : Relativized.Machine r k)
    (a : Fin q→Bool) (C : Config r k 2) (i t : ℕ) : (machine L lc R).scan (rightState a C) i t=R.scan C i t := by
  induction t generalizing i with
  | zero=>rfl
  | succ t ih=>
    simp only [Machine.scan]
    change (if C.tape R.port (i:ℤ) 1 then C.tape R.port (i:ℤ) 0::_ else [])=_
    rw [ih]

theorem right_tick (L : WordSimulation.MultiTape.Machine q k 2) (lc : Fin q→Bool) (R : Relativized.Machine r k)
    (A : Word→Bool) (t : ℕ) (a : Fin q→Bool) (C : Config r k 2) :
    (machine L lc R).tick A t (rightState a C)=rightState a (R.tick A t C) := by
  rw [Machine.tick,right_cmd,Machine.tick]
  cases h : R.command C with
  | halt=>rfl
  | localOp z=>rfl
  | ask u v=>simp only [Placed.mapped,right_scan];split <;> rfl

end Paper7.CircuitLanguages.Relativized.Handoff
#print axioms Paper7.CircuitLanguages.Relativized.Handoff.right_tick
