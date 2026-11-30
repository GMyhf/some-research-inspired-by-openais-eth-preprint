import Paper7.NativeDfsExchangeReady
import Paper7.CircuitOracleWitnessEditorMedia

/-! The caller reads three reserved data bits before choosing a local
transition, a genuine high-digit submission, or a final verdict.
The scan returns all three heads to their common origin. -/
namespace Paper7.OrdinaryMenuPublic.OracleHeader
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation FiniteControl
open NativeDfsControl.Exchange Scratch.Map
abbrev Phase:=Fin 16
abbrev Flags:=Bool×Bool×Bool
def blank:Flags:=(false,false,false)
def regs (v:Flags):Fin 3→Bool:=![v.1,v.2.1,v.2.2]
def flags (v:Fin 3→Bool):Flags:=(v 0,v 1,v 2)
def pose (p:Phase) (v:Flags):Fin 19→Bool:=FiniteControl.registers p (regs v)
def localCall:Phase:=10
def queryCall:Phase:=11
def exchangeCall:Phase:=12
def submitCall:Phase:=13
def accept:Phase:=14
def reject:Phase:=15
def operation (v:Flags):Phase:=
  if v.1 then localCall else if v.2.1 then (if v.2.2 then accept else reject) else queryCall
structure Move_ where
  pc:Phase
  info:Flags
  move:Fin 3
def read_ (p:Phase) (v:Flags) (bit:Bool):Option Move_:=
  match p.val with
  | 0=>some ⟨1,v,2⟩
  | 1=>some ⟨2,(bit,v.2.1,v.2.2),2⟩
  | 2=>some ⟨3,v,2⟩
  | 3=>some ⟨4,(v.1,bit,v.2.2),2⟩
  | 4=>some ⟨5,v,2⟩
  | 5=>some ⟨6,(v.1,v.2.1,bit),0⟩
  | 6=>some ⟨7,v,0⟩
  | 7=>some ⟨8,v,0⟩
  | 8=>some ⟨9,v,0⟩
  | 9=>some ⟨operation v,v,0⟩
  | _=>none
def program:Program (Fin 3) 15 3:=fun p v tapes=>
  (read_ p (flags v) (tapes 0 0)).map (fun m=>⟨m.pc,regs m.info,tapes,fun _=>m.move⟩)
def table:=FiniteControl.machine (Equiv.refl (Fin 3)) program
structure Scan where
  pc:Phase
  info:Flags
  pos:ℤ
def wordState (s:Scan) (x y:Bits):State (Fin 3) 15 3:=
  ⟨s.pc,regs s.info,fun _=>s.pos,atHome x y⟩
def frame (s:Scan) (x y:Bits):=placed (Equiv.refl (Fin 3)) (wordState s x y)
def tick (x:Bits) (s:Scan):Scan:=
  match read_ s.pc s.info (cell x s.pos 0) with
  | none=>s
  | some m=>⟨m.pc,m.info,s.pos+displacement m.move⟩
private theorem head_move (s:Scan) (x y:Bits) (m:Move_)
    (seen:read_ s.pc s.info (cell x s.pos 0)=some m):
    step table (frame s x y)=frame ⟨m.pc,m.info,s.pos+displacement m.move⟩ x y:=by
  let e:Event (Fin 3) 15 3:=⟨m.pc,regs m.info,fun i=>atHome x y i s.pos,fun _=>m.move⟩
  have run_:program s.pc (regs s.info) (fun i=>atHome x y i s.pos)=some e:=by
    change (read_ s.pc s.info (cell x s.pos 0)).map _=some e
    rw [seen];rfl
  have one_:=FiniteControl.one (Equiv.refl (Fin 3)) program (s:=wordState s x y) run_
  apply one_.trans
  apply congrArg (placed (Equiv.refl (Fin 3)))
  change State.mk _ _ (Store.mk _ (writeAt (atHome x y) s.pos (fun i=>atHome x y i s.pos)))=_
  rw [unchanged];rfl
theorem step_ (s:Scan) (x y:Bits):step table (frame s x y)=frame (tick x s) x y:=by
  cases h:read_ s.pc s.info (cell x s.pos 0) with
  | none=>
    rw [tick,h]
    apply WordSimulation.MultiTape.halted
    apply (FiniteControl.stopped (Equiv.refl (Fin 3)) program (wordState s x y)).mpr
    change (read_ s.pc s.info (cell x s.pos 0)).map _=none
    rw [h];rfl
  | some m=>rw [tick,h];exact head_move s x y m h
def walk (x:Bits) (s:Scan):ℕ→Scan
  | 0=>s
  | n+1=>tick x (walk x s n)
theorem walked (n:ℕ) (s:Scan) (x y:Bits):run table (frame s x y) n=frame (walk x s n) x y:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [run,ih,step_];rfl
private theorem payload (u v b:Bool) (w:Bits):
    let x:=record (u::v::b::w)
    cell x 1 0=u ∧ cell x 3 0=v ∧ cell x 5 0=b:=
  ⟨(raw_here [true] (true::v::true::b::pairs w++[false]) u).1,
   (raw_here [true,u,true] (true::b::pairs w++[false]) v).1,
   (raw_here [true,u,true,v,true] (pairs w++[false]) b).1⟩
def origin (p:Phase) (v:Flags):Scan:=⟨p,v,0⟩
theorem checked (u v b:Bool) (w y:Bits):
    let x:=record (u::v::b::w)
    run table (frame (origin 0 blank) x y) 10=frame (origin (operation (u,v,b)) (u,v,b)) x y:=by
  let x:=record (u::v::b::w)
  have facts:=payload u v b w
  change run table (frame (origin 0 blank) x y) 10=frame (origin (operation (u,v,b)) (u,v,b)) x y
  rw [walked]
  apply congrArg (fun s=>frame s x y)
  change walk x (origin 0 blank) 10=_
  have stop_:cell x 1 0=u:=facts.1
  have next_:cell x 3 0=v:=facts.2.1
  have verdict_:cell x 5 0=b:=facts.2.2
  have right : displacement (2:Fin 3)=1:=rfl
  have left : displacement (0:Fin 3)= -1:=rfl
  norm_num [walk,tick,origin,blank,read_,right,left,stop_,next_,verdict_]
theorem stopped (p:Phase) (v:Flags) (x y:Bits) (lo:10≤p.val):
    table.table[code (read (frame (origin p v) x y))]=none:=by
  apply (FiniteControl.stopped (Equiv.refl (Fin 3)) program (wordState (origin p v) x y)).mpr
  change (read_ p v (cell x 0 0)).map _=none
  fin_cases p <;> norm_num at lo <;> rfl
end Paper7.OrdinaryMenuPublic.OracleHeader
#print axioms Paper7.OrdinaryMenuPublic.OracleHeader.checked
#print axioms Paper7.OrdinaryMenuPublic.OracleHeader.stopped
