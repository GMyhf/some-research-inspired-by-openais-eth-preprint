import Paper7.OrdinaryMenuFiniteOracle
import Paper7.CircuitOracleWitnessEditorMedia
import Paper7.CircuitLanguageScratchFiles

/-! A reusable physical call in the adaptive receiver. Tape zero keeps
the complete suspended work file. Tape one holds the distinct framed
high-bit address. Tape two is its actual oracle port. On return the
address and port are erased and the reply occupies the reserved bit
of the work file. -/
namespace Paper7.OrdinaryMenuPublic.QueryReturn
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation FiniteControl Relativized
open Relativized.Counter Relativized.WitnessEditor Scratch.Map
abbrev PC:=Fin 10
abbrev Cell:=Fin 2→Bool
inductive Patch where
  | keep
  | clear
  | set (b:Bool)
def Patch.at_ (u:Patch) (v:Cell) : Cell := match u with
  | .keep=>v
  | .clear=>fun _=>false
  | .set b=>glyphBit b
def Writes (x y:Word) (i:ℤ) (u:Patch) := ∀z h,
  (if z=i then u.at_ (media x i) h else media x z h)=media y z h
theorem kept (x:Word) (i:ℤ) : Writes x x i .keep := unchanged x i
theorem append (x:Word) (v:Bool) : Writes x (x++[v]) x.length (.set v) := appended x v
theorem replaceAt (p t:Word) (a b:Bool) : Writes (p++a::t) (p++b::t) p.length (.set b) := replace p t a b
theorem removed (x:Word) (d:Bool) : Writes (x++[d]) x x.length .clear := by
  intro z h
  change (if z=(x.length:ℤ) then false else media (x++[d]) z h)=media x z h
  by_cases on:z=(x.length:ℤ)
  · rw [if_pos on,on]
    exact (Counter.blank x.reverse _ (by simp) _).symm
  · rw [if_neg on,←appended x d z h]
    exact if_neg on
structure Edit where
  next:PC
  saved:Bool
  dx:Move
  dy:Move
  dq:Move
  x:Patch:=.keep
  y:Patch:=.keep
  q:Patch:=.keep
def event (e:Edit) (v:Fin 3→Cell) : Event (Fin 3) 9 1 :=
  ⟨e.next,fun _=>e.saved,![e.x.at_ (v 0),e.y.at_ (v 1),e.q.at_ (v 2)],![e.dx.code,e.dy.code,e.dq.code]⟩
def route (p:PC) (b yw yPresent qPresent:Bool) : FiniteOracle.Op Edit :=
  match p.val with
  | 0=>if yw then .localOp ⟨1,b,.stay,.right,.stay,.keep,.keep,.keep⟩ else
      .ask ⟨2,false,.stay,.left,.stay,.keep,.clear,.keep⟩ ⟨2,true,.stay,.left,.stay,.keep,.clear,.keep⟩
  | 1=>.localOp ⟨0,b,.stay,.right,.right,.keep,.keep,.set yw⟩
  | 2=>if yPresent then .localOp ⟨2,b,.stay,.left,.stay,.keep,.clear,.keep⟩
      else .localOp ⟨3,b,.stay,.right,.left,.keep,.keep,.keep⟩
  | 3=>if qPresent then .localOp ⟨3,b,.stay,.stay,.left,.keep,.keep,.clear⟩
      else .localOp ⟨4,b,.right,.stay,.right,.keep,.keep,.keep⟩
  | 4=>.localOp ⟨5,b,.right,.stay,.stay,.set true,.keep,.keep⟩
  | 5=>.localOp ⟨6,b,.right,.stay,.stay,.keep,.keep,.keep⟩
  | 6=>.localOp ⟨7,b,.left,.stay,.stay,.set b,.keep,.keep⟩
  | 7=>.localOp ⟨8,b,.left,.stay,.stay,.keep,.keep,.keep⟩
  | 8=>.localOp ⟨9,b,.left,.stay,.stay,.keep,.keep,.keep⟩
  | _=>.stop
def lift (f:Edit→E) : FiniteOracle.Op Edit→FiniteOracle.Op E
  | .stop=>.stop
  | .localOp e=>.localOp (f e)
  | .ask n y=>.ask (f n) (f y)
def program : FiniteOracle.Program 9 1 3 := fun p b v=>
  lift (fun e=>event e v) (route p (b 0) (v 1 0) (v 1 1) (v 2 1))
def device := FiniteOracle.machine program 2 (by decide) 0 0 (fun _=>false)
def state (p:PC) (b:Bool) (x y q:Word) (i j h:ℤ) : State (Fin 3) 9 1 :=
  ⟨p,fun _=>b,![i,j,h],![media x,media y,media q]⟩
def frame (p:PC) (b:Bool) (x y q:Word) (i j h:ℤ) := FiniteOracle.config (state p b x y q i j h)
def selected (p:PC) (b:Bool) (y q:Word) (j h:ℤ) :=
  route p b (media y j 0) (media y j 1) (media q h 1)
theorem applied (p:PC) (b:Bool) (x y q x' y' q':Word) (i j h:ℤ) (e:Edit)
    (hx:Writes x x' i e.x) (hy:Writes y y' j e.y) (hq:Writes q q' h e.q) :
    let s:=state p b x y q i j h
    FiniteOracle.config (operate s.mem (event e (scanned s.mem)))=
      frame e.next e.saved x' y' q' (e.dx.int i) (e.dy.int j) (e.dq.int h) := by
  apply ReductionLanguages.config_ext
  · rfl
  · funext a;fin_cases a <;>rfl
  · funext a z k;fin_cases a
    · exact hx z k
    · exact hy z k
    · exact hq z k
theorem moved (A:Word→Bool) (t:ℕ) (p:PC) (b:Bool) (x y q x' y' q':Word) (i j h:ℤ) (e:Edit)
    (go:selected p b y q j h=.localOp e) (hx:Writes x x' i e.x) (hy:Writes y y' j e.y) (hq:Writes q q' h e.q) :
    device.tick A t (frame p b x y q i j h)=
      frame e.next e.saved x' y' q' (e.dx.int i) (e.dy.int j) (e.dq.int h) := by
  let s:=state p b x y q i j h
  have actual:program s.pc s.regs (scanned s.mem)=.localOp (event e (scanned s.mem)):=by
    change lift _ (selected p b y q j h)=_
    rw [go]
    rfl
  exact (FiniteOracle.local_tick program 2 (by decide) 0 0 (fun _=>false) A t actual).trans
    (applied p b x y q x' y' q' i j h e hx hy hq)
theorem port (p:PC) (b:Bool) (x y q:Word) (i j h:ℤ) (t:ℕ) (room:q.length≤t) :
    device.scan (frame p b x y q i j h) 0 t=q := by
  let C:=frame p b x y q i j h
  have end_:C.tape device.port ((0+q.length:ℕ):ℤ) 1=false:=by simpa only [Nat.zero_add] using right_blank q
  rw [←Nat.add_sub_of_le room,Relativized.Machine.scan_blank _ _ 0 _ _ end_]
  have eq_:=RawWriter.scan_ofFn device C 0 q.length (fun z:Fin q.length=>q[z.val])
    (fun z=>by rw [Nat.zero_add];exact (observes q _ z.isLt).1)
    (fun z=>by rw [Nat.zero_add];exact (observes q _ z.isLt).2)
  simpa only [List.ofFn_getElem] using eq_
theorem stop (b:Bool) (x:Word) : device.command (frame 9 b x [] [] 0 0 0)=.halt :=
  FiniteOracle.halted program 2 (by decide) 0 0 (fun _=>false) rfl
end Paper7.OrdinaryMenuPublic.QueryReturn
#print axioms Paper7.OrdinaryMenuPublic.QueryReturn.moved
#print axioms Paper7.OrdinaryMenuPublic.QueryReturn.port
