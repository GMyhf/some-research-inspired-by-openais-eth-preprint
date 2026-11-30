import Paper7.CircuitOracleWitnessEditorSteps

namespace Paper7.CircuitLanguages.Relativized.WitnessEditor
open WordSimulation.MultiTape Counter

theorem return_output (A : Word→Bool) (t : ℕ) (x q o : Word) (i j n : ℕ) (hn:n≤o.length):
    Goes A t (frame x q o 8 i j ((n:ℤ)-1)) n (frame x q o 8 i j (-1)):=by
  induction n generalizing t with
  | zero=>rfl
  | succ n ih=>
    let e:Edit:=⟨8,.stay,.stay,.left,none,none⟩
    have seen:media o n 1=true:=(observes o n (by omega)).1
    have op:fetched x q o 8 i j n=.local_ e:=by simp [fetched,route,e,seen]
    have step_:=moved A t x q o q o 8 i j n e op (unchanged _ _) (unchanged _ _)
    change machine.execute A (t+1) (machine.tick A t (frame x q o 8 i j (((n+1:ℕ):ℤ)-1))) n=_
    rw [show ((n+1:ℕ):ℤ)-1=(n:ℤ) by omega,step_]
    simpa [e,Move.int,Move.code,displacement,sub_eq_add_neg] using ih (t+1) (by omega)

theorem finished (A : Word→Bool) (t : ℕ) (x q o : Word) (j : ℕ):
    Goes A t (frame x q o 3 x.length j o.length) (o.length+2) (frame x q o 9 x.length j 0) ∧
      machine.command (frame x q o 9 x.length j 0)=.halt:=by
  let e:Edit:=⟨8,.stay,.stay,.left,none,none⟩
  have op:fetched x q o 3 x.length j o.length=.local_ e:=by simp [fetched,route,e,right_blank]
  have start_:Goes A t (frame x q o 3 x.length j o.length) 1 (frame x q o 8 x.length j ((o.length:ℤ)-1)):=by
    simpa [Goes,Machine.execute,e,Move.int,Move.code,displacement,sub_eq_add_neg] using
      moved A t x q o q o 3 x.length j o.length e op (unchanged _ _) (unchanged _ _)
  let f:Edit:=⟨9,.stay,.stay,.right,none,none⟩
  have end_:fetched x q o 8 x.length j (-1)=.local_ f:=by simp [fetched,route,f,left_blank]
  have result:Goes A (t+(1+o.length)) (frame x q o 8 x.length j (-1)) 1 (frame x q o 9 x.length j 0):=by
    simpa [Goes,Machine.execute,f,Move.int,Move.code,displacement] using
      moved A (t+(1+o.length)) x q o q o 8 x.length j (-1) f end_ (unchanged _ _) (unchanged _ _)
  constructor
  · have back:=join start_ (return_output A (t+1) x q o x.length j o.length le_rfl)
    simpa only [show 1+o.length+1=o.length+2 by omega] using join back result
  · rw [lookup];rfl

end Paper7.CircuitLanguages.Relativized.WitnessEditor
#print axioms Paper7.CircuitLanguages.Relativized.WitnessEditor.finished
