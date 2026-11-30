import Paper7.CircuitLanguagePhysicalControl
import Paper7.CircuitOraclePhysicalTime

/-! A finite-control event program may submit exactly the bytes already
present on one named physical tape. Local and oracle transitions use
the same ordinary actions and signed unit head motions. -/
namespace Paper7.OrdinaryMenuPublic.FiniteOracle
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation FiniteControl Relativized
inductive Op (E:Type) where
  | stop
  | localOp (event:E)
  | ask (no yes:E)
def Op.command (f:E→Action q k 2) : Op E→Command q k
  | .stop=>.halt
  | .localOp e=>.localOp (f e)
  | .ask n y=>.ask (f n) (f y)
abbrev Program (p b k:ℕ) := Fin (p+1)→(Fin b→Bool)→(Fin k→Fin 2→Bool)→Op (Event (Fin k) p b)
variable {p b k:ℕ} (P:Program p b k) (port:Fin k) (sep:port.val≠0) (accept:Fin (p+1+b))
def dispatch (v:Query (p+1+b) k 2→Bool) : Command (p+1+b) k :=
  (P (phase (v∘Sum.inl)) (fun i=>v (.inl (Fin.natAdd (p+1) i))) (fun i j=>v (.inr (i,j)))).command
    (action (Equiv.refl _))
def machine (start:Fin (p+1)) (flags:Fin b→Bool) : Relativized.Machine (p+1+b) k :=
  ⟨Vector.ofFn (fun i=>dispatch P (decodeKey i)),port,sep,registers start flags,accept⟩
variable (start:Fin (p+1)) (flags:Fin b→Bool)
local notation "M" => machine P port sep accept start flags
abbrev config (s:State (Fin k) p b) := placed (Equiv.refl _) s
theorem fetched (s:State (Fin k) p b) :
    (M).command (config s)=(P s.pc s.regs (scanned s.mem)).command (action (Equiv.refl _)) := by
  change (Vector.ofFn _)[(code (read (config s))).val]=_
  rw [Vector.getElem_ofFn,decode_code]
  change (P (phase (registers s.pc s.regs)) (fun i=>registers s.pc s.regs (Fin.natAdd (p+1) i)) _).command _=_
  rw [phase_exact]
  simp only [registers,Fin.addCases_right]
  rfl
theorem local_tick (A:Word→Bool) (elapsed:ℕ) {s:State (Fin k) p b} {e:Event (Fin k) p b}
    (run:P s.pc s.regs (scanned s.mem)=.localOp e) :
    (M).tick A elapsed (config s)=config (operate s.mem e) := by
  rw [Relativized.Machine.tick,fetched,run]
  rfl
theorem submit (A:Word→Bool) (elapsed:ℕ) {s:State (Fin k) p b} {no yes:Event (Fin k) p b}
    (run:P s.pc s.regs (scanned s.mem)=.ask no yes) :
    (M).tick A elapsed (config s)=config (operate s.mem
      (if A ((M).scan (config s) 0 elapsed) then yes else no)) := by
  rw [Relativized.Machine.tick,fetched,run]
  change applyAction (if _ then _ else _) _=_
  split <;>rfl
theorem halted {s:State (Fin k) p b} (run:P s.pc s.regs (scanned s.mem)=.stop) :
    (M).command (config s)=.halt := by rw [fetched,run];rfl

def Goes (R:Relativized.Machine q K) (A:Word→Bool) (elapsed ticks:ℕ) (from_ to_:Config q K 2) :=
  R.execute A elapsed from_ ticks=to_
namespace Goes
variable {R:Relativized.Machine q K} {A:Word→Bool} {elapsed t u:ℕ} {x y z:Config q K 2}
theorem one (step:R.tick A elapsed x=y) : Goes R A elapsed 1 x y := step
theorem then_ (before:Goes R A elapsed t x y) (after:Goes R A (elapsed+t) u y z) :
    Goes R A elapsed (t+u) x z := by
  unfold Goes at *
  rw [Relativized.Machine.execute_add,before]
  exact after
end Goes
end Paper7.OrdinaryMenuPublic.FiniteOracle
#print axioms Paper7.OrdinaryMenuPublic.FiniteOracle.local_tick
#print axioms Paper7.OrdinaryMenuPublic.FiniteOracle.submit
