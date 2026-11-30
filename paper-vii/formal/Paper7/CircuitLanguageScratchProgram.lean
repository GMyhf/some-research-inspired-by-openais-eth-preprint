import Paper7.CircuitLanguageScratchEdit

/-! A fixed ordinary streaming map of an arbitrary ordinary
transducer. Records are self-delimited: each input bit uses a true
marker and its value, a false marker closes a record, and the first
blank closes the list. A separate phase clears every marked cell
before reusing the same scratch tapes for the next invocation. -/
namespace Paper7.CircuitLanguages.Preparation.Scratch.Map
open FiniteControl WordSimulation.MultiTape ReductionLanguages
abbrev P := 12
abbrev Pc := Fin (P+1)
abbrev initial : Pc := 0
abbrev scan : Pc := 1
abbrev copy : Pc := 2
abbrev seek : Pc := 3
abbrev compute : Pc := 4
abbrev land : Pc := 5
abbrev emit : Pc := 6
abbrev bit : Pc := 7
abbrev left : Pc := 8
abbrev right : Pc := 9
abbrev rewind : Pc := 10
abbrev stop : Pc := 11

def external (x y : Fin 3) (w : Option Bool := none) : Changes (Fin 2) :=
  ⟨fun i=>if i=0 then x else y,fun i=>if i=0 then none else w.map dataBit⟩
def selected (i : Fin k) (d : Fin 3) (w : Option Glyph := none) : Changes (Fin k) :=
  ⟨fun j=>if j=i then d else 1,fun j=>if j=i then w else none⟩
def allMarks (v : Bool) (_ : Fin k) : Option Glyph := some (solid v)
def markOne (i : Fin k) (j : Fin k) : Option Glyph := if j=i then some (solid true) else none
def noneMarks (_ : Fin k) : Option Glyph := none
def input (D : Decider) (out : Fin D.k) : Fin D.k := ⟨0,Nat.zero_lt_of_lt out.isLt⟩
def command (D : Decider) (out : Fin D.k) : Program (TapeId D.k) P D.q := fun pc r v=>
  let h:=input D out
  let go:=fun (dest : Pc) (x : Changes (Fin 2)) (w : Changes (Fin D.k)) (m : Fin D.k→Option Glyph)=>
    some (event dest r v x w m)
  if pc=initial then
    if v src 1 then go scan idle idle (allMarks true) else go rewind (external 1 0) idle noneMarks
  else if pc=scan then
    if v src 0 then go copy (external 2 1) idle (markOne h) else go seek (external 2 1) idle (markOne h)
  else if pc=copy then go scan (external 2 1) (selected h 2 (some (dataBit (v src 0)))) noneMarks
  else if pc=seek then
    if v (mark h) 0 then go seek idle (selected h 0) noneMarks
    else some (event compute D.control v idle (selected h 2) noneMarks)
  else if pc=compute then
    let key : Query D.q D.k 2→Bool:=Sum.elim r (fun z=>v (work z.1) z.2)
    match D.machine.table[code key] with
    | none=>go emit idle idle noneMarks
    | some a=>some (event land a.register v idle ⟨a.move,fun i=>some (a.write i)⟩ noneMarks)
  else if pc=land then go compute idle idle (allMarks true)
  else if pc=emit then
    if v (work out) 1 then go bit (external 1 2 (some true)) idle (markOne out)
    else go left (external 1 2 (some false)) idle (markOne out)
  else if pc=bit then go emit (external 1 2 (some (v (work out) 0))) (selected out 2) noneMarks
  else if pc=left then
    if ∀i,v (mark i) 0=false then go right idle ⟨fun _=>2,fun _=>none⟩ noneMarks
    else go left idle ⟨fun i=>if v (mark i) 0 then 0 else 1,fun _=>none⟩ noneMarks
  else if pc=right then
    if ∀i,v (mark i) 0=false then go initial idle idle noneMarks else
      let erase:=fun i=>if v (mark i) 0 then some (solid false) else none
      go right idle ⟨fun i=>if v (mark i) 0 then 2 else 1,erase⟩ erase
  else if pc=rewind then
    if v dst 1 then go rewind (external 1 0) idle noneMarks else go stop (external 1 2) idle noneMarks
  else none

def device (D : Decider) (out : Fin D.k) : Decider :=
  ⟨_,_,FiniteControl.machine (layout D.k) (command D out),registers initial D.control,0⟩
def output (D : Decider) (out : Fin D.k) : Fin (device D out).k := layout D.k dst
def framed (ex : Store (Fin 2)) (b : Store (Fin k)) (m : Marks k) (pc : Pc) (r : Fin q→Bool) : State (TapeId k) P q :=
  ⟨pc,r,joined ex b m⟩
def travel (D : Decider) (out : Fin D.k) (s t : State (TapeId D.k) P D.q) (n : ℕ) :=
  run (device D out).machine (placed (layout D.k) s) n=placed (layout D.k) t
theorem join {D : Decider} {out : Fin D.k} {s t u : State (TapeId D.k) P D.q}
    (a : travel D out s t n) (b : travel D out t u m) : travel D out s u (n+m) := by
  unfold travel at *;rw [Sequential.run_add,a,b]

end Paper7.CircuitLanguages.Preparation.Scratch.Map
#print axioms Paper7.CircuitLanguages.Preparation.Scratch.Map.join
