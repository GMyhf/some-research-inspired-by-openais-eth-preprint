import Paper7.CircuitLanguageScratchMap
import Paper7.CircuitOracleCountDriverRun

/-! A single ordinary oracle machine reads framed addresses from its
real source tape. It appends every payload bit to its own query port,
submits the completed address, saves the genuine answer in a distinct
output cell, and erases the whole query before processing the next. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.QueryList
open Preparation.Scratch.Map Streams WordSimulation.MultiTape

def move (dest : Fin 3) (bit : Option Bool) : Edit 0 3 := ⟨dest,.right,fun _=>.stay,bit⟩
def program : Code 0 3 := ⟨0,0,fun p sn=>if p=0 then if sn.present then
  .move (move (if sn.value then 1 else 2) none) else .stop else if p=1 then .move (move 0 (some sn.value)) else .ask 0 0⟩
def device := Streams.machine program
def state (pc : Fin 3) (i : ℕ) (w : Word) : State 0 3 := ⟨pc,i,fun _=>0,w.reverse⟩
def visitFee (w : Word) := 3*w.length+3

theorem digit (l u tail out : Word) (v : Bool) (A : Word→Bool) (e : ℕ) :
    let x:=Fields.word (l++true::v::tail)
    device.execute A e (active x (state 0 l.length u) out) 2=active x (state 0 (l.length+2) (u++[v])) out := by
  dsimp only
  let x:=Fields.word (l++true::v::tail)
  have hit:=raw_here l (v::tail) true
  have op : program.fetch 0 (snapshot x (state 0 l.length u))=.move (move 1 none) := by
    change (if RawWriter.sourceCell x l.length 1 then _ else _)=_;rw [hit.2];change Event.move (move (if RawWriter.sourceCell x l.length 0 then 1 else 2) none)=_;rw [hit.1];rfl
  have first:=edited program x (state 0 l.length u) out A e _ op
  have stage : edit (state 0 l.length u) (move 1 none)=state 1 (l.length+1) u := by
    simp [state,edit,move,Move.int,Move.nat,Move.code,displacement,emit]
  rw [stage] at first
  have e2 : (l++[true])++v::tail=l++true::v::tail := by simp
  have hit2:=(raw_here (l++[true]) tail v).1
  rw [e2,List.length_append,List.length_singleton] at hit2
  have op2 : program.fetch 1 (snapshot x (state 1 (l.length+1) u))=.move (move 0 (some v)) := by
    change .move (move 0 (some (RawWriter.sourceCell x ((l.length+1:ℕ):ℤ) 0)))=Event.move _
    rw [show RawWriter.sourceCell x ((l.length+1:ℕ):ℤ) 0=v from hit2]
  have second:=edited program x (state 1 (l.length+1) u) out A (e+1) _ op2
  have stage2 : edit (state 1 (l.length+1) u) (move 0 (some v))=state 0 (l.length+2) (u++[v]) := by
    simp [state,edit,move,Move.int,Move.nat,Move.code,displacement,emit,add_assoc]
  rw [stage2] at second
  change device.execute A e (active x (state 0 l.length u) out) (1+1)=_
  rw [Machine.execute_add,show device.execute A e (active x (state 0 l.length u) out) 1=active x (state 1 (l.length+1) u) out from first]
  exact second

theorem delimiter (l w tail out : Word) (A : Word→Bool) (e : ℕ) (room : w.length≤e+1) :
    let x:=Fields.word (l++false::tail)
    device.execute A e (active x (state 0 l.length w) out) (1+(w.length+2))=
      active x (state 0 (l.length+1) []) (A w::out) := by
  dsimp only
  let x:=Fields.word (l++false::tail)
  have hit:=raw_here l tail false
  have op : program.fetch 0 (snapshot x (state 0 l.length w))=.move (move 2 none) := by
    change (if RawWriter.sourceCell x l.length 1 then _ else _)=_;rw [hit.2];change Event.move (move (if RawWriter.sourceCell x l.length 0 then 1 else 2) none)=_;rw [hit.1];rfl
  have first:=edited program x (state 0 l.length w) out A e _ op
  have stage : edit (state 0 l.length w) (move 2 none)=state 2 (l.length+1) w := by
    simp [state,edit,move,Move.int,Move.nat,Move.code,displacement,emit]
  rw [stage] at first
  have second:=Streams.submitted program x (state 2 (l.length+1) w) out A (e+1) (by simpa [state] using room) 0 0 (by rfl)
  change device.execute A e (active x (state 0 l.length w) out) (1+(w.length+2))=_
  rw [Machine.execute_add,show device.execute A e (active x (state 0 l.length w) out) 1=active x (state 2 (l.length+1) w) out from first]
  simpa [state] using second

end Paper7.CircuitLanguages.Relativized.Counter.QueryList
#print axioms Paper7.CircuitLanguages.Relativized.Counter.QueryList.delimiter
