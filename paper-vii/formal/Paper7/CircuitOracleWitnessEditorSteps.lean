import Paper7.CircuitOracleWitnessEditor

namespace Paper7.CircuitLanguages.Relativized.WitnessEditor
open WordSimulation.MultiTape Counter

abbrev Goes (A : Word→Bool) (elapsed : ℕ) (C : Config 4 3 2) (t : ℕ) (D : Config 4 3 2) :=
  machine.execute A elapsed C t=D
theorem join {A : Word→Bool} {t n s : ℕ} {C D E : Config 4 3 2} (a:Goes A t C n D) (b:Goes A (t+n) D s E):
    Goes A t C (n+s) E:=by change machine.execute A t C (n+s)=E;rw [Machine.execute_add,a,b]

def Bit (x : Word) (i : ℕ) (b : Bool):Prop:=media x i 1=true ∧ media x i 0=b
theorem present_bit (x : Word) (i : ℕ) (b : Bool) (at_:x[i]?=some b):Bit x i b:=by
  have len:i<x.length:=by by_contra hi;rw [List.getElem?_eq_none (by omega)] at at_;contradiction
  have seen:=observes x i len
  rw [List.getElem?_eq_getElem len,Option.some.injEq] at at_
  exact ⟨seen.1,seen.2.trans at_⟩

theorem pair (A : Word→Bool) (t : ℕ) (x q : Word) (i : ℕ) (b : Bool)
    (tag:Bit x i true) (data_:Bit x (i+1) b):
    Goes A t (frame x q [] 0 i q.length 0) 2 (frame x (q++[b]) [] 0 ((i:ℤ)+2) ((q.length:ℤ)+1) 0):=by
  let e:Edit:=⟨1,.right,.stay,.stay,none,none⟩
  let f:Edit:=⟨0,.right,.right,.stay,some b,none⟩
  have op:fetched x q [] 0 i q.length 0=.local_ e:=by simp [fetched,route,e,tag.1,tag.2]
  have next_:machine.tick A t (frame x q [] 0 i q.length 0)=frame x q [] 1 (i+1:ℕ) q.length 0:=by
    simpa [e,Move.int,Move.code,displacement] using moved A t x q [] q [] 0 i q.length 0 e op (unchanged _ _) (unchanged _ _)
  have digit:media x ((i:ℤ)+1) 0=b:=by exact_mod_cast data_.2
  have op':fetched x q [] 1 (i+1:ℕ) q.length 0=.local_ f:=by simp [fetched,route,f,digit]
  have finish:=moved A (t+1) x q [] (q++[b]) [] 1 (i+1:ℕ) q.length 0 f op' (appended q b) (unchanged _ _)
  change machine.tick A (t+1) (machine.tick A t (frame x q [] 0 i q.length 0))=_
  rw [next_];simpa [f,Move.int,Move.code,displacement,add_assoc] using finish

theorem rewind (A : Word→Bool) (t : ℕ) (x q : Word) (i : ℕ) (n : ℕ) (hn:n≤q.length):
    Goes A t (frame x q [] 2 i ((n:ℤ)-1) 0) n (frame x q [] 2 i (-1) 0):=by
  induction n generalizing t with
  | zero=>rfl
  | succ n ih=>
    let e:Edit:=⟨2,.stay,.left,.stay,none,none⟩
    have live:media q n 1=true:=(observes q n (by omega)).1
    have op:fetched x q [] 2 i n 0=.local_ e:=by simp [fetched,route,e,live]
    have next_:=moved A t x q [] q [] 2 i n 0 e op (unchanged _ _) (unchanged _ _)
    change machine.execute A (t+1) (machine.tick A t (frame x q [] 2 i (((n+1:ℕ):ℤ)-1) 0)) n=_
    rw [show ((n+1:ℕ):ℤ)-1=(n:ℤ) by omega,next_]
    simpa [e,Move.int,Move.code,displacement,sub_eq_add_neg] using ih (t+1) (by omega)

theorem entered (A : Word→Bool) (t : ℕ) (x q : Word) (i : ℕ) (stopBit:Bit x i false):
    Goes A t (frame x q [] 0 i q.length 0) (q.length+2) (frame x q [] 3 (i+1:ℕ) 0 0):=by
  let e:Edit:=⟨2,.right,.left,.stay,none,none⟩
  have op:fetched x q [] 0 i q.length 0=.local_ e:=by simp [fetched,route,e,stopBit.1,stopBit.2]
  have first:Goes A t (frame x q [] 0 i q.length 0) 1 (frame x q [] 2 (i+1:ℕ) ((q.length:ℤ)-1) 0):=by
    simpa [Goes,Machine.execute,e,Move.int,Move.code,displacement,sub_eq_add_neg] using
      moved A t x q [] q [] 0 i q.length 0 e op (unchanged _ _) (unchanged _ _)
  let f:Edit:=⟨3,.stay,.right,.stay,none,none⟩
  have last_:fetched x q [] 2 (i+1:ℕ) (-1) 0=.local_ f:=by simp [fetched,route,f,left_blank]
  have home:Goes A (t+(1+q.length)) (frame x q [] 2 (i+1:ℕ) (-1) 0) 1 (frame x q [] 3 (i+1:ℕ) 0 0):=by
    simpa [Goes,Machine.execute,f,Move.int,Move.code,displacement] using moved A (t+(1+q.length)) x q [] q [] 2 (i+1:ℕ) (-1) 0 f last_ (unchanged _ _) (unchanged _ _)
  have back:=join first (rewind A (t+1) x q (i+1) q.length le_rfl)
  simpa only [show 1+q.length+1=q.length+2 by omega] using join back home

end Paper7.CircuitLanguages.Relativized.WitnessEditor
#print axioms Paper7.CircuitLanguages.Relativized.WitnessEditor.entered
