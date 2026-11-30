import Paper7.CircuitOracleRelativeClasses

/-! Ordinary two-track computations embed on the same raw input, with
a distinct physically allocated query tape. No transition asks it. -/
namespace Paper7.CircuitLanguages.Relativized.Complexity
open WordSimulation WordSimulation.MultiTape ReductionLanguages Preparation

def localMachine (D : Decider):Relativized.Machine D.q (D.k+2):=
  let E:=extended D 2
  ⟨E.machine.table.map Handoff.localCommand,Fin.last (D.k+1),by simp,E.control,E.accept⟩
theorem local_table (D : Decider) (C : Config D.q (D.k+2) 2):
    (localMachine D).command C=Handoff.localCommand ((extended D 2).machine.table.get (code (read C))):=by
  change ((extended D 2).machine.table.map Handoff.localCommand)[(code (read C)).val]=_
  rw [Vector.getElem_map];rfl
theorem local_tick (D : Decider) (A : Word→Bool) (t : ℕ) (C : Config D.q (D.k+2) 2):
    (localMachine D).tick A t C=step (extended D 2).machine C:=by
  cases h:(extended D 2).machine.table.get (code (read C)) with
  | none=>rw [Machine.tick,local_table,h,halted _ _ h];rfl
  | some a=>
    rw [Machine.tick,local_table,h]
    change applyAction a C=applyAction (((extended D 2).machine.table.get (code (read C))).getD _) C
    rw [h];rfl
theorem local_run (D : Decider) (A : Word→Bool) (t u : ℕ) (C : Config D.q (D.k+2) 2):
    (localMachine D).execute A u C t=run (extended D 2).machine C t:=by
  induction t generalizing u C with
  | zero=>rfl
  | succ t ih=>rw [Machine.execute,ih,local_tick,Nat.add_comm t 1,Sequential.run_add];rfl

theorem local_observed (D : Decider) (A : Word→Bool) (x : Input) (t : ℕ) (stop : D.stopped (run D.machine (D.initial x) t)):
    let R:=(localMachine D).execute A 0 ((localMachine D).initial x) t
    (localMachine D).command R=.halt ∧ (localMachine D).readout R=(run D.machine (D.initial x) t).register D.accept:=by
  let E:=extended D 2
  let B:=run E.machine (E.initial x) t
  have sim:Placement.restrict (leftLayout D.k 2) (.refl 2) B=run D.machine (D.initial x) t:=
    (Placement.run_exact ..).trans (congrArg (fun C=>run D.machine C t) (extended_start D 2 x))
  have done_:E.stopped B:=by
    apply (Placement.stopped_exact _ _ D.machine B).mpr;rw [sim];exact stop
  have actual:(localMachine D).execute A 0 ((localMachine D).initial x) t=B:=local_run ..
  have table_:(extended D 2).machine.table.get (code (read B))=none:=done_
  have ending:(localMachine D).command B=.halt:=by rw [local_table,table_];rfl
  dsimp only;rw [actual]
  refine ⟨ending,?_⟩
  rw [Machine.readout,ending]
  exact congrArg (fun C=>Config.register C D.accept) sim

theorem lift_np (A : Word→Bool) (L : Language) (H : ReductionLanguages.NP L):NP A L:=by
  obtain ⟨V,c,d,member⟩:=H
  let M:=localMachine V.decider
  have halts_:Halts A M (fun n=>V.coefficient*(n+1)^V.degree):=by
    intro x;obtain ⟨t,ht,stop⟩:=V.halts x
    exact ⟨t,ht,(local_observed V.decider A x t stop).1⟩
  refine ⟨⟨_,_,M,_,_,halts_⟩,c,d,fun x=>(member x).trans ?_⟩
  apply exists_congr;intro y
  obtain ⟨t,_,stop,meaning⟩:=accepts_clock V.decider _ V.halts (pair x y)
  obtain ⟨halt,answer⟩:=local_observed V.decider A _ t stop
  exact meaning.symm.trans ((congrArg (fun b:Bool=>b=true) answer.symm).to_iff.trans (observed _ t halt))

end Paper7.CircuitLanguages.Relativized.Complexity
#print axioms Paper7.CircuitLanguages.Relativized.Complexity.lift_np



