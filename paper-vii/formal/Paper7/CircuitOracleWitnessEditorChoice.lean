import Paper7.CircuitOracleWitnessEditorSteps
import Paper7.CircuitOracleWitnessTokenKernel

namespace Paper7.CircuitLanguages.Relativized.WitnessEditor
open WordSimulation.MultiTape Counter

theorem ask (A : Word→Bool) (t : ℕ) (x q o q' o' : Word) (p : PC) (i j h : ℤ) (a b : Edit)
    (op:fetched x q o p i j h=.submit a b) (cap:q.length≤t) (r : Edit) (choice:(if A q then b else a)=r)
    (qw:Written q q' j r.cell) (ow:Written o o' h r.answer):
    machine.tick A t (frame x q o p i j h)=frame x q' o' r.dest (r.input.int i) (r.query.int j) (r.output.int h):=by
  rw [Machine.tick,lookup,op]
  change applyAction (if A (machine.scan _ 0 t) then action _ b else action _ a) _=_
  rw [submitted_word _ q _ _ _ _ _ t cap]
  have z:(if A q then action (read (frame x q o p i j h)) b else action (read (frame x q o p i j h)) a)=action (read (frame x q o p i j h)) r:=by
    cases eq:A q <;>simp_all
  rw [z];exact applied _ _ _ _ _ _ _ _ _ _ qw ow

theorem plain (A : Word→Bool) (t : ℕ) (x q o : Word) (i j : ℕ) (tag:Bit x i false):
    Goes A t (frame x q o 3 i j o.length) 1 (frame x q o 3 (i+1:ℕ) (j+1:ℕ) o.length):=by
  let e:Edit:=⟨3,.right,.right,.stay,none,none⟩
  have op:fetched x q o 3 i j o.length=.local_ e:=by simp only [fetched,route,tag.1,tag.2];rfl
  simpa [Goes,Machine.execute,e,Move.int,Move.code,displacement] using
    moved A t x q o q o 3 i j o.length e op (unchanged _ _) (unchanged _ _)

theorem choice (A : Word→Bool) (t : ℕ) (x pre rest o : Word) (i : ℕ) (tag:Bit x i true)
    (cap:(pre++true::false::rest).length≤t):
    let q:=pre++true::true::rest;let u:=pre++true::false::rest;let bit:=!A u
    ∃v≤5,Goes A t (frame x q o 3 i pre.length o.length) v
      (frame x (pre++WitnessTokens.pair (some bit)++rest) (o++[bit]) 3 (i+2:ℕ) (pre.length+2:ℕ) (o.length+1:ℕ)):=by
  let q:=pre++true::true::rest
  let u:=pre++true::false::rest
  let L:=pre.length
  let O:=o.length
  let e:Edit:=⟨4,.right,.right,.stay,none,none⟩
  let f:Edit:=⟨5,.stay,.stay,.stay,some false,none⟩
  let a:Edit:=⟨6,.stay,.left,.right,some true,some true⟩
  let b:Edit:=⟨3,.right,.right,.right,none,some false⟩
  let g:Edit:=⟨7,.stay,.right,.stay,some false,none⟩
  let k:Edit:=⟨3,.right,.right,.stay,none,none⟩
  have op:fetched x q o 3 i L O=.local_ e:=by simp only [fetched,route,tag.1,tag.2];rfl
  have one:Goes A t (frame x q o 3 i L O) 1 (frame x q o 4 (i+1:ℕ) (L+1:ℕ) O):=by
    simpa [Goes,Machine.execute,e,Move.int,Move.code,displacement] using
      moved A t x q o q o 3 i L O e op (unchanged _ _) (unchanged _ _)
  have ed:Written q u (L+1:ℕ) (some false):=by
    simpa only [L,List.length_append,List.length_singleton,List.append_assoc,List.singleton_append,q,u] using replace (pre++[true]) rest true false
  have two:Goes A (t+1) (frame x q o 4 (i+1:ℕ) (L+1:ℕ) O) 1 (frame x u o 5 (i+1:ℕ) (L+1:ℕ) O):=by
    simpa [Goes,Machine.execute,f,Move.int,Move.code,displacement] using
      moved A (t+1) x q o u o 4 (i+1:ℕ) (L+1:ℕ) O f rfl ed (unchanged _ _)
  have asked:=join one two
  have cap':u.length≤t+2:=by dsimp [u];omega
  cases answer:A u with
  | true=>
    have run_:Goes A (t+2) (frame x u o 5 (i+1:ℕ) (L+1:ℕ) O) 1 (frame x u (o++[false]) 3 (i+2:ℕ) (L+2:ℕ) (O+1:ℕ)):=by
      simpa [Goes,Machine.execute,b,Move.int,Move.code,displacement,add_assoc] using
        ask A (t+2) x u o u (o++[false]) 5 (i+1:ℕ) (L+1:ℕ) O a b rfl cap' _ (if_pos answer) (unchanged _ _) (appended o false)
    refine ⟨3,by decide,?_⟩
    simpa only [show A (pre++true::false::rest)=true from answer,Bool.not_true,WitnessTokens.pair,WitnessTokens.permitted,List.append_assoc,List.cons_append,List.nil_append] using join asked run_
  | false=>
    have undo:Written u q (L+1:ℕ) (some true):=by
      simpa only [L,List.length_append,List.length_singleton,List.append_assoc,List.singleton_append,u,q] using replace (pre++[true]) rest false true
    have tick_:Goes A (t+2) (frame x u o 5 (i+1:ℕ) (L+1:ℕ) O) 1 (frame x q (o++[true]) 6 (i+1:ℕ) L (O+1:ℕ)):=by
      simpa [Goes,Machine.execute,a,Move.int,Move.code,displacement] using
        ask A (t+2) x u o q (o++[true]) 5 (i+1:ℕ) (L+1:ℕ) O a b rfl cap' a (if_neg (fun yes_=>Bool.false_ne_true (answer.symm.trans yes_))) undo (appended o true)
    let q':=pre++false::true::rest
    have next_:Goes A (t+3) (frame x q (o++[true]) 6 (i+1:ℕ) L (O+1:ℕ)) 1
        (frame x q' (o++[true]) 7 (i+1:ℕ) (L+1:ℕ) (O+1:ℕ)):=by
      simpa [Goes,Machine.execute,g,Move.int,Move.code,displacement] using
        moved A (t+3) x q (o++[true]) q' (o++[true]) 6 (i+1:ℕ) L (O+1:ℕ) g rfl (replace pre (true::rest) true false) (unchanged _ _)
    have last_:Goes A (t+4) (frame x q' (o++[true]) 7 (i+1:ℕ) (L+1:ℕ) (O+1:ℕ)) 1
        (frame x q' (o++[true]) 3 (i+2:ℕ) (L+2:ℕ) (O+1:ℕ)):=by
      simpa [Goes,Machine.execute,k,Move.int,Move.code,displacement,add_assoc] using
        moved A (t+4) x q' (o++[true]) q' (o++[true]) 7 (i+1:ℕ) (L+1:ℕ) (O+1:ℕ) k rfl (unchanged _ _) (unchanged _ _)
    refine ⟨5,by decide,?_⟩
    simpa only [show A (pre++true::false::rest)=false from answer,Bool.not_false,WitnessTokens.pair,WitnessTokens.permitted,List.append_assoc,List.cons_append,List.nil_append] using join (join (join asked tick_) next_) last_

end Paper7.CircuitLanguages.Relativized.WitnessEditor
#print axioms Paper7.CircuitLanguages.Relativized.WitnessEditor.choice
