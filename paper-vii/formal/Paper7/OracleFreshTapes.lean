import Paper7.CircuitOraclePhysicalPlacement
import Paper7.CircuitOracleCountStreamsInitial

/-! Unused tapes stay genuinely blank through local transitions and
both possible responses to every oracle query. -/
namespace Paper7.CircuitLanguages.Relativized.Placed
open WordSimulation WordSimulation.MultiTape Placement Preparation

theorem unused_action (T : Layout k K) (C : Config q K 2) (a : Action q k 2) (j : Fin K)
    (unused : T.lookup j=none):
    (applyAction (action T (Layout.refl 2) (read C) a) C).head j=C.head j ∧
      (applyAction (action T (Layout.refl 2) (read C) a) C).tape j=C.tape j:=by
  constructor
  · simp [applyAction,action,unused,displacement]
  · funext z h
    simp only [applyAction,action,unused]
    by_cases here:z=C.head j <;> simp [here,MultiTape.read]

theorem unused_step (T : Layout k K) (M : Relativized.Machine q k) (sep : (T.slot M.port).val≠0)
    (A : Word→Bool) (time : ℕ) (C : Config q K 2) (j : Fin K) (unused : T.lookup j=none):
    ((machine T M sep).tick A time C).head j=C.head j ∧
      ((machine T M sep).tick A time C).tape j=C.tape j:=by
  rw [Machine.tick,fetch]
  cases h:M.command (restrict T (Layout.refl 2) C) with
  | halt=>exact ⟨rfl,rfl⟩
  | localOp a=>exact unused_action T C a j unused
  | ask a b=>
    simp only [mapped]
    split <;> exact unused_action T C _ j unused

theorem unused_run (T : Layout k K) (M : Relativized.Machine q k) (sep : (T.slot M.port).val≠0)
    (A : Word→Bool) (time n : ℕ) (C : Config q K 2) (j : Fin K) (unused : T.lookup j=none):
    ((machine T M sep).execute A time C n).head j=C.head j ∧
      ((machine T M sep).execute A time C n).tape j=C.tape j:=by
  induction n generalizing time C with
  | zero=>exact ⟨rfl,rfl⟩
  | succ n ih=>
    have step_:=unused_step T M sep A time C j unused
    have rest:=ih (time+1) ((machine T M sep).tick A time C)
    exact ⟨rest.1.trans step_.1,rest.2.trans step_.2⟩

def extended (M : Relativized.Machine q k) (r : ℕ):Relativized.Machine q (k+r):=
  machine (leftLayout k r) M (by change M.port.val≠0;exact M.separate)

theorem extended_start (M : Relativized.Machine q k) (r : ℕ) (x : ReductionLanguages.Input):
    restrict (leftLayout k r) (Layout.refl 2) ((extended M r).initial x)=M.initial x:=rfl

theorem extended_run (M : Relativized.Machine q k) (r : ℕ) (x : ReductionLanguages.Input)
    (A : Word→Bool) (t : ℕ):
    restrict (leftLayout k r) (Layout.refl 2) ((extended M r).execute A 0 ((extended M r).initial x) t)=
      M.execute A 0 (M.initial x) t:=by
  exact (execute (leftLayout k r) M (by change M.port.val≠0;exact M.separate)
    ((extended M r).initial x) A 0 t).trans
    (congrArg (fun s=>M.execute A 0 s t) (extended_start M r x))

theorem extra_blank (M : Relativized.Machine q k) (r : ℕ) (x : ReductionLanguages.Input)
    (A : Word→Bool) (t : ℕ) (j : Fin r):
    let C:=(extended M r).execute A 0 ((extended M r).initial x) t
    C.head (Fin.natAdd k j)=0 ∧ ∀z b,C.tape (Fin.natAdd k j) z b=false:=by
  have outside : (leftLayout k r).lookup (Fin.natAdd k j)=none:=by simp [leftLayout,Layout.prefix]
  have eq:=unused_run (leftLayout k r) M (by change M.port.val≠0;exact M.separate) A 0 t
    ((extended M r).initial x) (Fin.natAdd k j) outside
  refine ⟨eq.1,?_⟩
  intro z b
  apply (congrArg (fun c=>c z b) eq.2).trans
  rw [Counter.Streams.raw_cells,if_neg]
  have positive:=M.port.isLt
  simp;omega

#print axioms unused_run
#print axioms extra_blank
end Paper7.CircuitLanguages.Relativized.Placed
