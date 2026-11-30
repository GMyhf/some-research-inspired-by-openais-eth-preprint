import Paper7.CircuitLanguageExactWidthSharpCells

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
open Relativized WordSimulation.MultiTape ReductionLanguages FiniteControl

abbrev Pc:=Fin 15
abbrev init : Pc:=0
abbrev initialBack : Pc:=1
abbrev measure : Pc:=2
abbrev measureBit : Pc:=3
abbrev separator : Pc:=4
abbrev toCopy : Pc:=5
abbrev copy : Pc:=6
abbrev copyBit : Pc:=7
abbrev toDigits : Pc:=8
abbrev digit : Pc:=9
abbrev digitBit : Pc:=10
abbrev carry : Pc:=11
abbrev toFront : Pc:=12
abbrev outBack : Pc:=13
abbrev done : Pc:=14

structure Op where
  pc : Pc
  src : Fin 3
  ctr : Fin 3
  dst : Fin 3
  store : Option Bool:=none
  emit : Option Bool:=none

def motion (pc : Pc) (i j o : Fin 3):Op:=⟨pc,i,j,o,none,none⟩
def printing (pc : Pc) (i j : Fin 3) (b : Bool):Op:=⟨pc,i,j,2,none,some b⟩
def marking (pc : Pc) (i j : Fin 3) (b : Bool):Op:=⟨pc,i,j,1,some b,none⟩
def rule (pc : Pc) (x y z : Glyph):Option Op:=match pc.val with
  | 0=>if x 0 then some (marking init 2 2 false) else some (motion initialBack 0 0 1)
  | 1=>if x 1 then some (motion initialBack 0 1 1) else some (motion toFront 2 1 1)
  | 2=>if x 1 then some (printing measureBit 1 1 true) else some (printing separator 1 1 true)
  | 3=>some (printing measure 2 1 true)
  | 4=>some (printing toCopy 0 1 false)
  | 5=>if x 1 then some (motion toCopy 0 1 1) else some (motion copy 2 1 1)
  | 6=>if x 1 then some (printing copyBit 1 1 true) else some (motion toDigits 0 1 1)
  | 7=>some (printing copy 2 1 (x 0))
  | 8=>if x 1 then some (motion toDigits 0 1 1) else some (motion digit 2 1 1)
  | 9=>if y 1 then some (printing digitBit 1 1 true) else some (printing carry 1 0 false)
  | 10=>some (printing digit 1 2 (y 0))
  | 11=>if y 1 then (if y 0 then some (marking carry 1 0 false) else some (marking toFront 1 0 true)) else some (motion outBack 1 1 0)
  | 12=>if y 1 then some (motion toFront 1 0 1) else some (motion measure 1 2 1)
  | 13=>if z 1 then some (motion outBack 1 1 0) else some (motion done 1 1 2)
  | _=>none

def event_ (a : Op) (v : Fin 3→Glyph):Event (Fin 3) 14 0:=
  ⟨a.pc,Fin.elim0,![v 0,a.store.elim (v 1) occupied,a.emit.elim (v 2) occupied],![a.src,a.ctr,a.dst]⟩
def program : FiniteControl.Program (Fin 3) 14 0:=fun pc _ v=>(rule pc (v 0) (v 1) (v 2)).map (fun a=>event_ a v)
def device:Decider:=⟨15,3,FiniteControl.machine (Equiv.refl _) program,registers init Fin.elim0,0⟩

structure Image where
  pc : Pc
  i : ℤ
  j : ℤ
  h : ℤ
  counter : Word
  out : Word

def state (xs : Word) (s : Image):FiniteControl.State (Fin 3) 14 0:=
  ⟨s.pc,Fin.elim0,![s.i,s.j,s.h],![wordCell xs,wordCell s.counter,wordCell s.out]⟩
def physical (xs : Word) (s : Image):=placed (Equiv.refl _) (state xs s)
def Travel (xs : Word) (s t : Image) (n : ℕ):Prop:=run device.machine (physical xs s) n=physical xs t
def at_ (pc : Pc) (i j : ℤ) (counter out : Word):Image:=⟨pc,i,j,out.length,counter,out⟩

theorem together {xs : Word} {s t u : Image} (h:Travel xs s t n) (g:Travel xs t u m):Travel xs s u (n+m):=by
  unfold Travel at *;rw [Sequential.run_add,h,g]

theorem one (xs : Word) (s : Image) (a : Op) (ys text : Word)
    (ok:rule s.pc (wordCell xs s.i) (wordCell s.counter s.j) (wordCell s.out s.h)=some a)
    (updated:alter s.counter s.j a.store=wordCell ys) (written:alter s.out s.h a.emit=wordCell text):
    Travel xs s ⟨a.pc,s.i+displacement a.src,s.j+displacement a.ctr,s.h+displacement a.dst,ys,text⟩ 1:=by
  let v:=scanned (state xs s).mem
  have op:program s.pc Fin.elim0 v=some (event_ a v):=by
    change (rule s.pc (wordCell xs s.i) (wordCell s.counter s.j) (wordCell s.out s.h)).map _=_
    rw [ok];rfl
  have applied:=FiniteControl.one (Equiv.refl (Fin 3)) program (s:=state xs s) op
  change step device.machine (physical xs s)=_
  rw [show step device.machine (physical xs s)=_ from applied]
  apply congrArg (placed (Equiv.refl (Fin 3)))
  change operate _ _=state xs _
  unfold operate state event_
  congr 2
  · funext i;fin_cases i <;>rfl
  · funext i p h
    fin_cases i
    · change (if p=s.i then wordCell xs s.i h else wordCell xs p h)=_
      split <;>simp_all
    · have eq:=congrFun (congrFun updated p) h
      change (if p=s.j then a.store.elim (wordCell s.counter s.j) occupied h else wordCell s.counter p h)=_
      by_cases same:p=s.j
      · subst p;simpa only [alter,if_true] using eq
      · simpa only [alter,if_neg same] using eq
    · have eq:=congrFun (congrFun written p) h
      change (if p=s.h then a.emit.elim (wordCell s.out s.h) occupied h else wordCell s.out p h)=_
      by_cases same:p=s.h
      · subst p;simpa only [alter,if_true] using eq
      · simpa only [alter,if_neg same] using eq

theorem stopped (xs : Word) (s : Image) (h:s.pc=done):device.stopped (physical xs s):=by
  apply (FiniteControl.stopped ..).mpr
  change (rule s.pc _ _ _).map _=none;rw [h];rfl

end Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.one

