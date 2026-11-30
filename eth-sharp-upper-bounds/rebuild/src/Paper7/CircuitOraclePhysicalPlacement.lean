import Paper7.CircuitOraclePhysicalTime
import Paper7.CircuitLanguageTapeLayout

/-! Place an arbitrary oracle machine on chosen physical tapes. Every
query uses its designated real port and both possible transitions are
placed by the same injection as a local transition. -/
namespace Paper7.CircuitLanguages.Relativized.Placed
open WordSimulation.MultiTape Placement

def mapped (f : Action q k 2→Action r K 2) : Command q k→Command r K
  | .halt=>.halt
  | .localOp a=>.localOp (f a)
  | .ask a b=>.ask (f a) (f b)

def lookup (T : Layout k K) (M : Relativized.Machine q k) (v : Query q K 2→Bool) :=
  mapped (action T (Layout.refl 2) v) M.table[code (query T (Layout.refl 2) v)]

def machine (T : Layout k K) (M : Relativized.Machine q k) (sep : (T.slot M.port).val≠0) :
    Relativized.Machine q K :=
  ⟨Vector.ofFn (fun i=>lookup T M (decodeKey i)),T.slot M.port,sep,M.control,M.accept⟩

theorem fetch (T : Layout k K) (M : Relativized.Machine q k) (sep : (T.slot M.port).val≠0)
    (C : Config q K 2) : (machine T M sep).command C=
      mapped (action T (Layout.refl 2) (read C)) (M.command (restrict T (Layout.refl 2) C)) := by
  change (Vector.ofFn _)[(code (read C)).val]=_
  rw [Vector.getElem_ofFn]
  exact congrArg (lookup T M) (decode_code (read C))

theorem tape (T : Layout k K) (M : Relativized.Machine q k) (sep : (T.slot M.port).val≠0)
    (C : Config q K 2) (i len : ℕ) :
    (machine T M sep).scan C i len=M.scan (restrict T (Layout.refl 2) C) i len := by
  induction len generalizing i with
  | zero=>rfl
  | succ n ih=>
    simp only [Machine.scan]
    change (if C.tape (T.slot M.port) (i:ℤ) 1 then C.tape (T.slot M.port) (i:ℤ) 0::_ else [])=_
    split <;> expose_names <;> simp_all [restrict,Layout.refl]

theorem step (T : Layout k K) (M : Relativized.Machine q k) (sep : (T.slot M.port).val≠0)
    (C : Config q K 2) (A : Word→Bool) (t : ℕ) : restrict T (Layout.refl 2) ((machine T M sep).tick A t C)=
    M.tick A t (restrict T (Layout.refl 2) C) := by
  rw [Machine.tick,fetch,Machine.tick]
  cases H : M.command (restrict T (Layout.refl 2) C) with
  | halt=>rfl
  | localOp a=>exact restrict_action .. 
  | ask a b=>
    simp only [mapped,tape]
    split <;> exact restrict_action ..

theorem execute (T : Layout k K) (M : Relativized.Machine q k) (sep : (T.slot M.port).val≠0)
    (C : Config q K 2) (A : Word→Bool) (t len : ℕ) :
    restrict T (Layout.refl 2) ((machine T M sep).execute A t C len)=M.execute A t (restrict T (Layout.refl 2) C) len := by
  induction len generalizing t C with
  | zero=>rfl
  | succ n ih=>rw [Machine.execute,Machine.execute,ih,step]

theorem stopped (T : Layout k K) (M : Relativized.Machine q k) (sep : (T.slot M.port).val≠0)
    (C : Config q K 2) : (machine T M sep).command C=.halt ↔ M.command (restrict T (Layout.refl 2) C)=.halt := by
  rw [fetch];cases M.command _ <;> simp [mapped]

end Paper7.CircuitLanguages.Relativized.Placed
#print axioms Paper7.CircuitLanguages.Relativized.Placed.execute
