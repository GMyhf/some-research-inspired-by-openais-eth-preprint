import Paper7.CircuitOracleCountStreamsLift
import Paper7.CircuitOracleCountStreamsInitial

/-! A fixed ordinary controller runs the one-time preparation, calls
a variable-index printer repeatedly, submits its physical query and
keeps its response. The loop counter is an actual designated tape head. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.CountController
open Streams

def left (b : ℕ) (i : Fin a) := i.castAdd (b+1)
def right (a : ℕ) (i : Fin b) := Fin.natAdd a i.castSucc
def test (a b : ℕ) := Fin.natAdd a (Fin.last b)
def advance (j : Fin r) (dest : Fin p) : Edit r p := ⟨dest,.stay,fun i=>if i=j then .left else .stay,none⟩

def routed (f : Fin p→Fin q) (exit : Event r q) : Event r p→Event r q
  | .stop=>exit | .move e=>route f (.move e) | .ask no yes=>.ask (f no) (f yes)

def code (init : Code r a) (write : Code r b) (j : Fin r) : Code r (a+(b+1)) :=
  ⟨left b init.first,test a b,fun pc sn=>Fin.addCases
    (fun i=>routed (left b) (.move (Counter.idle (right a write.first))) (init.fetch i sn))
    (Fin.lastCases (if sn.zero j then .stop else .move (advance j (right a write.first)))
      (fun i=>routed (right a) (.ask (test a b) (test a b)) (write.fetch i sn))) pc⟩

theorem start_op (I : Code r a) (W : Code r b) (j : Fin r) (i : Fin a) (sn : Snap r) :
    (code I W j).fetch (left b i) sn=routed (left b) (.move (Counter.idle (right a W.first))) (I.fetch i sn) := by simp [code,left]

theorem write_op (I : Code r a) (W : Code r b) (j : Fin r) (i : Fin b) (sn : Snap r) :
    (code I W j).fetch (right a i) sn=routed (right a) (.ask (test a b) (test a b)) (W.fetch i sn) := by simp [code,right]

theorem test_op (I : Code r a) (W : Code r b) (j : Fin r) (sn : Snap r) :
    (code I W j).fetch (test a b) sn=if sn.zero j then .stop else .move (advance j (right a W.first)) := by simp only [code,test,Fin.addCases_right,Fin.lastCases_last]

theorem idle_data (d : Data r) (old : Fin p) (new : Fin p) : edit (d.atPC old) (Counter.idle new)=d.atPC new := by
  cases d;simp [Data.atPC,edit,Counter.idle,Move.int,Move.nat,Move.code,WordSimulation.MultiTape.displacement,emit]

def lower (d : Data r) (j : Fin r) : Data r := {d with regs:=fun i=>if i=j then d.regs i-1 else d.regs i}

theorem lower_data (d : Data r) (j : Fin r) (old new : Fin p) :
    edit (d.atPC old) (advance j new)=(lower d j).atPC new := by
  cases d
  simp [Data.atPC,edit,advance,lower,Move.int,Move.code,WordSimulation.MultiTape.displacement,emit]
  funext i
  by_cases h : i=j <;> simp [h,Move.nat]

theorem start (I W : Piece r) (j : Fin r) (pure : Local I.code) (x : ReductionLanguages.Input)
    (A : Word→Bool) (d : Data r) (B : ℕ) (ready : Runs I x A Data.empty d B) :
    let P := code I.code W.code j
    ∃t≤B+2,(Streams.machine P).execute A 0 ((Streams.machine P).initial x) t=active x (d.atPC (right I.phases W.code.first)) [] := by
  let P := code I.code W.code j
  let M := Streams.machine P
  obtain ⟨i,stop,u,fit,path⟩ := fragment (dest:=P) (left W.phases) pure
    (fun z sn e h=>by rw [start_op,h];rfl) x A Data.empty d B ready [] 1
  let s := d.atPC (left W.phases i)
  have zero : P.fetch s.pc (snapshot x s)=.move (Counter.idle (right I.phases W.code.first)) := by
    change (code ..).fetch (left W.phases i) _=_
    rw [start_op]
    change routed _ _ (I.code.fetch i (snapshot x (d.atPC i)))=_
    rw [stop];rfl
  have jump := edited P x s [] A (1+u) _ zero
  refine ⟨1+u+1,by omega,?_⟩
  change M.execute A 0 (M.initial x) ((1+u)+1)=_
  rw [Machine.execute_add,show M.execute A 0 (M.initial x) (1+u)=_ from ?_]
  · change M.tick A (0+(1+u)) (active x s [])=_
    rw [Nat.zero_add,jump,idle_data]
  · rw [Machine.execute_add]
    change M.execute A (0+1) (M.tick A 0 (M.initial x)) u=_
    rw [Streams.initialized];exact path

end Paper7.CircuitLanguages.Relativized.Counter.CountController
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CountController.start
