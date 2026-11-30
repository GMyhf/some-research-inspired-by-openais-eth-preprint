import Paper7.NativeDfsCallbackSpace
import Paper7.NativeDfsExternalOrdinary

/-! Exchange two standard files on finite physical tapes. The source
may be longer or shorter than the reply. Both heads and the marker
head move together, and the old reply and temporary origin bit are
erased before the next invocation. -/
namespace Paper7.NativeDfsControl.Exchange
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation FiniteControl Relativized
open CircuitLanguages.Preparation.Scratch.Map
abbrev Bits:=List Bool
abbrev Cell:=Fin 2→Bool
abbrev Head:=Fin 3
abbrev Mode:=Fin 7
def start:Mode:=0
def inspect:Mode:=1
def issue:Mode:=2
def stamp:Mode:=3
def scan:Mode:=4
def rewind:Mode:=5
def done_:Mode:=6
def emptyRegs:Fin 0→Bool:=Fin.elim0
def drive (next:Mode) (move:Fin 3) (write:Head→Cell):Event Head 6 0:=
  ⟨next,emptyRegs,write,fun _=>move⟩
def painter (v:Head→Cell) (mark:Bool):Head→Cell:=fun i=>if i=2 then (fun _=>mark) else v i
def copy (v:Head→Cell):Head→Cell:=fun i=>if i=0 then v 1 else if i=1 then (fun _=>false) else v i
def driver:Program Head 6 0:=fun mode _ v=>
  if mode=start then some (drive inspect 2 v)
  else if mode=inspect then some (drive (if v 0 0 then done_ else issue) 0 v)
  else if mode=stamp then some (drive scan 1 (painter v true))
  else if mode=scan then
    if v 0 1 || v 1 1 then some (drive scan 2 (copy v))
    else some (drive rewind 1 v)
  else if mode=rewind then
    if v 2 0 then some (drive start 1 (painter v false)) else some (drive rewind 0 v)
  else none

def real:=FiniteControl.machine (Equiv.refl Head) driver
def state (pc:Mode) (pos:ℤ) (tapes:Head→ℤ→Cell):Config 7 3 2:=
  placed (Equiv.refl Head) (⟨pc,emptyRegs,fun _=>pos,tapes⟩:State Head 6 0)
def writeAt (f:Head→ℤ→Cell) (z:ℤ) (y:Head→Cell):Head→ℤ→Cell:=
  fun i k b=>if k=z then y i b else f i k b

theorem motion (pc next:Mode) (pos:ℤ) (f:Head→ℤ→Cell) (d:Fin 3) (y:Head→Cell)
    (exec:driver pc emptyRegs (fun i=>f i pos)=some (drive next d y)):
    step real (state pc pos f)=state next (pos+displacement d) (writeAt f pos y):=
  FiniteControl.one (Equiv.refl Head) driver (s:=⟨pc,emptyRegs,fun _=>pos,f⟩) exec

theorem active (pc next:Mode) (pos:ℤ) (f:Head→ℤ→Cell) (d:Fin 3) (y:Head→Cell)
    (exec:driver pc emptyRegs (fun i=>f i pos)=some (drive next d y)):
    real.table[code (read (state pc pos f))]≠none:=by
  rw [show real.table[code (read (state pc pos f))]=_ from
    FiniteControl.fetched (Equiv.refl Head) driver (⟨pc,emptyRegs,fun _=>pos,f⟩:State Head 6 0)]
  change (driver pc emptyRegs (fun i=>f i pos)).map _≠none
  rw [exec];exact Option.some_ne_none _

theorem unchanged (t:Head→ℤ→Cell) (pos:ℤ):writeAt t pos (fun i=>t i pos)=t:=by
  funext i j b;by_cases h:j=pos <;>simp [writeAt,h]

def cell (x:Bits):ℤ→Cell:=RawWriter.sourceCell (Fields.word x)
def mark (tag:Bool) (z:ℤ) (_:Fin 2):Bool:=tag&&decide (z=0)
def media (x y:Bits) (tag:Bool) (p:ℕ):Head→ℤ→Cell:=fun i z b=>
  if i=0 then (if z<(p:ℤ) then cell y z b else cell x z b)
  else if i=1 then (if z<(p:ℤ) then false else cell y z b)
  else mark tag z b
def atHome (x y:Bits):Head→ℤ→Cell:=fun i z b=>if i=0 then cell x z b else if i=1 then cell y z b else false

theorem negative (x:Bits) {z:ℤ} (h:z<0) (b:Fin 2):cell x z b=false:=by
  simp [cell,RawWriter.sourceCell,h]
theorem past (x:Bits) {z:ℤ} (h:(x.length:ℤ)≤z) (b:Fin 2):cell x z b=false:=by
  have len:(Fields.word x).1=x.length:=rfl
  have z0:0≤z:=by omega
  have over:¬z.toNat<(Fields.word x).1:=by rw [len];omega
  simp [cell,RawWriter.sourceCell,show ¬z<0 by omega,over]
theorem live (x:Bits) (j:ℕ):cell x j 1=decide (j<x.length):=by
  simp only [cell,RawWriter.sourceCell,Int.natCast_nonneg,not_lt_of_ge,Int.toNat_natCast]
  by_cases hj:j<x.length
  · have h:j<(Fields.word x).1:=hj
    simp [h,hj]
  · have h:¬j<(Fields.word x).1:=hj
    simp [h,hj]

theorem initial_media (x y:Bits):media x y false 0=atHome x y:=by
  funext i z b
  by_cases neg:z<0
  · simp [media,atHome,mark,neg,negative _ neg]
  · simp [media,atHome,mark,neg]

theorem marked (x y:Bits):writeAt (atHome x y) 0 (painter (fun i=>atHome x y i 0) true)=media x y true 0:=by
  funext i z b;by_cases at_:z=0
  · subst z;fin_cases i <;>rfl
  · rw [show writeAt (atHome x y) 0 (painter _ true) i z b=atHome x y i z b from if_neg at_]
    have m:media x y true 0 i z b=media x y false 0 i z b:=by simp only [media,mark,decide_eq_false at_,Bool.and_false]
    rw [m,initial_media]

theorem advanced (x y:Bits) (j:ℕ):writeAt (media x y true j) j (copy (fun i=>media x y true j i j))=
    media x y true (j+1):=by
  funext i z b;by_cases at_:z=(j:ℤ)
  · subst z;fin_cases i <;>simp [writeAt,copy,media,mark]
  · have order:z<((j+1:ℕ):ℤ)↔z<(j:ℤ):=by omega
    simp only [writeAt,if_neg at_,media,order]

theorem complete (x y:Bits):media x y true (max x.length y.length)=
    fun i z b=>if i=0 then cell y z b else if i=1 then false else mark true z b:=by
  funext i z b
  by_cases inside:z<((max x.length y.length:ℕ):ℤ)
  · simp only [media,if_pos inside]
  · have a:(x.length:ℤ)≤z:=by omega
    have b':(y.length:ℤ)≤z:=by omega
    simp only [media,if_neg inside,past x a,past y b']

theorem cleared (y:Bits):
    let t:=fun (i:Head) z b=>if i=0 then cell y z b else if i=1 then false else mark true z b
    writeAt t 0 (painter (fun i=>t i 0) false)=atHome y []:=by
  dsimp only;funext i z b
  have blank:cell [] z b=false:=by by_cases neg:z<0;exact negative _ neg b;exact past _ (by simp;omega) b
  by_cases at_:z=0
  · subst z;fin_cases i <;>simp [writeAt,painter,atHome,blank]
  · simp only [writeAt,if_neg at_,atHome,mark,decide_eq_false at_,Bool.and_false,blank]
end Paper7.NativeDfsControl.Exchange
#print axioms Paper7.NativeDfsControl.Exchange.advanced
#print axioms Paper7.NativeDfsControl.Exchange.complete
