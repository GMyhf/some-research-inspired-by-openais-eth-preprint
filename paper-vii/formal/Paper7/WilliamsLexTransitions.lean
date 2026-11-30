import Paper7.WilliamsLexTape

namespace Paper7.WilliamsLex
open WordSimulation.MultiTape ReductionLanguages CircuitLanguages.Relativized
open CircuitLanguages.Preparation.CountCompiler.Sharp
private theorem still : displacement (1:Fin 3)=0:=rfl
private theorem right : displacement (2:Fin 3)=1:=rfl
theorem tag_step (A:Word→Bool) (e:ℕ) (X Y:Word) (i j:ℤ) (b:Bool) (input:wordCell X i 0=b):
    machine.tick A e (view (control 0) i j X Y)=view (control (if b then 1 else 2)) (i+1) j X Y:=by
  let C:=view (control 0) i j X Y
  have bit:WordSimulation.MultiTape.read C (.inr (0,0))=b:=input
  have rule:cmd (read C)=.localOp (act (control (if b then 1 else 2)) 2 1 (read C) none):=by
    change (if WordSimulation.MultiTape.read C (.inr (0,0)) then _ else _)=_
    cases b <;>rw [bit] <;>rfl
  change machine.tick A e C=_;rw [Machine.tick,fetched,rule]
  simpa only [C,still,right,Int.add_zero] using
    perform (control 0) (control (if b then 1 else 2)) i j X Y Y 2 1 none (keep ..)
theorem copy_step (A:Word→Bool) (e:ℕ) (X Y:Word) (i:ℤ) (b:Bool) (input:wordCell X i 0=b):
    machine.tick A e (view (control 1) i (Y.length:ℤ) X Y)=
      view (control 0) (i+1) ((Y.length:ℤ)+1) X (Y++[b]):=by
  let C:=view (control 1) i (Y.length:ℤ) X Y
  have bit:WordSimulation.MultiTape.read C (.inr (0,0))=b:=input
  have rule:cmd (read C)=.localOp (act (control 0) 2 2 (read C) (some b)):=by
    change Command.localOp (act (control 0) 2 2 (read C) (some (WordSimulation.MultiTape.read C (.inr (0,0)))))=_
    rw [bit]
  change machine.tick A e C=_;rw [Machine.tick,fetched,rule]
  exact perform _ _ i _ X Y _ 2 2 _ (append_cell ..)
theorem write_step (A:Word→Bool) (e:ℕ) (X Y:Word) (i:ℤ):
    machine.tick A e (view (control 2) i (Y.length:ℤ) X Y)=
      view (control 3) i (Y.length:ℤ) X (Y++[false]):=by
  let C:=view (control 2) i (Y.length:ℤ) X Y
  have rule:cmd (read C)=.localOp (act (control 3) 1 1 (read C) (some false)):=rfl
  change machine.tick A e C=_;rw [Machine.tick,fetched,rule]
  simpa only [still,right,Int.add_zero] using
    perform (control 2) (control 3) i _ X Y _ 1 1 (some false) (append_cell Y false)
theorem ask_step (A:Word→Bool) (e:ℕ) (X Y:Word) (i:ℤ) (more:Bool) (input:wordCell X i 0=more)
    (sufficient:Y.length+1≤e):
    let b:=!(A (Y++[false]))
    machine.tick A e (view (control 3) i (Y.length:ℤ) X (Y++[false]))=
      if more then view (control 2) (i+1) ((Y.length:ℤ)+1) X (Y++[b])
      else view (control 4 b) i (Y.length:ℤ) X (Y++[b]):=by
  let C:=view (control 3) i (Y.length:ℤ) X (Y++[false])
  let b:=!(A (Y++[false]))
  have bit:WordSimulation.MultiTape.read C (.inr (0,0))=more:=input
  have rule:cmd (read C)=.ask (respond (read C) false) (respond (read C) true):=rfl
  have scan:machine.scan C 0 e=Y++[false]:=scanned _ _ _ X _ e (by simpa using sufficient)
  change machine.tick A e C=_
  rw [Machine.tick,fetched,rule,scan]
  have result:(if A (Y++[false]) then respond (read C) true else respond (read C) false)=respond (read C) (A (Y++[false])):=by
    cases A (Y++[false]) <;>rfl
  change applyAction (if A (Y++[false]) then respond (read C) true else respond (read C) false) C=_
  rw [result,respond,bit]
  cases more
  · change applyAction (act (control 4 b) 1 1 (read C) (some b)) C=_
    simpa only [C,still,right,Int.add_zero] using
      perform (control 3) (control 4 b) i _ X (Y++[false]) (Y++[b]) 1 1 (some b) (replace_cell Y [] false b)
  · exact perform (control 3) (control 2) i _ X (Y++[false]) (Y++[b]) 2 2 (some b) (replace_cell Y [] false b)
theorem stopped (b:Bool) (i j:ℤ) (X Y:Word):
    let C:=view (control 4 b) i j X Y
    machine.command C=.halt ∧ machine.readout C=b:=by dsimp only;rw [Machine.readout,fetched];exact ⟨rfl,rfl⟩
end Paper7.WilliamsLex
#print axioms Paper7.WilliamsLex.ask_step
