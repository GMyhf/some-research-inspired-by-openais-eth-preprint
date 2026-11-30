import Paper7.CircuitLanguageTrackEmission
import Paper7.WordMultiTapeMeasuredJoin

/-! Read the single physically emitted bit. The caller starts just past
that bit, moves its real output head left, and stores the symbol under
it in the accepting control register before halting. -/
namespace Paper7.CircuitLanguages.Preparation.FamilyDecision.Reader
open WordSimulation.MultiTape

def entry:Fin 3→Bool:=![false,false,false]
def see:Fin 3→Bool:=![true,false,false]
def finalBits (b : Bool):Fin 3→Bool:=![true,true,b]
def movement (out : Fin k) (i : Fin k): Fin 3:=if i=out then 0 else 1
def go (out : Fin k) (v : Query 3 k 8→Bool):Option (Action 3 k 8):=
  if v (.inl 0) then
    if v (.inl 1) then none else some ⟨finalBits (v (.inr (out,0))),fun i h=>v (.inr (i,h)),fun _=>1⟩
  else some ⟨see,fun i h=>v (.inr (i,h)),movement out⟩
def machine (out : Fin k):Machine 3 k 8:=⟨Vector.ofFn (fun j=>go out (decodeKey j))⟩
theorem fetched (out : Fin k) (C : Config 3 k 8) : (machine out).table[code (read C)]=go out (read C):=by
  change (Vector.ofFn _)[(code (read C)).val]=_;rw [Vector.getElem_ofFn,decode_code]

def crept (out : Fin k) (C : Config q k 8):Config 3 k 8:=⟨see,fun i=>C.head i+displacement (movement out i),C.tape⟩
theorem first (out : Fin k) (C : Config q k 8) :
    step (machine out) (Sequential.transfer entry C)=crept out C:=by
  unfold step result;rw [fetched]
  change applyAction ⟨see,fun i h=>C.tape i (C.head i) h,movement out⟩ _=_
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,rfl,?_⟩;funext i z h;change (if z=C.head i then C.tape i (C.head i) h else C.tape i z h)=C.tape i z h
  by_cases pos:z=C.head i <;> simp [pos]

theorem read_bit (out : Fin k) (C : Config q k 8) (home : C.head out=1) :
    let R:=run (machine out) (Sequential.transfer entry C) 2
    R.register 2=C.tape out 0 0 ∧ (machine out).table.get (code (read R))=none:=by
  let A:=crept out C
  have pos : A.head out=0:=by simp [A,crept,movement,displacement,home]
  let b:=C.tape out 0 0
  let take:Action 3 k 8:=⟨finalBits b,fun i h=>A.tape i (A.head i) h,fun _=>1⟩
  have hit : go out (read A)=some take:=by
    change some ⟨finalBits (A.tape out (A.head out) 0),_,_⟩=some take
    rw [pos];rfl
  have second : step (machine out) A=applyAction take A:=by unfold step result;rw [fetched,hit];rfl
  have exactRun : run (machine out) (Sequential.transfer entry C) 2=applyAction take A:=by
    change step _ (step _ (Sequential.transfer entry C))=_;rw [first];exact second
  dsimp only;rw [exactRun];constructor
  · rfl
  · change (machine out).table[code (read (applyAction take A))]=none;rw [fetched];rfl

end Paper7.CircuitLanguages.Preparation.FamilyDecision.Reader
#print axioms Paper7.CircuitLanguages.Preparation.FamilyDecision.Reader.read_bit

