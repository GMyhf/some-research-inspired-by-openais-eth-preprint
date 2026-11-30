import Paper7.WordMultiTapeUniformFamily

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay
open WordSimulation.MultiTape Interpreter RecordSource StreamCode

/-- Four control phases. The last phase rewinds the immutable source tape. -/
structure Control where
  mode : Mode
  a : Bool
  b : Bool

def pack (c : Control):Fin 4→Bool:=![modes.put c.mode 0,modes.put c.mode 1,c.a,c.b]
def unpack (v : Fin 4→Bool):Control:=⟨modes.get ![v 0,v 1],v 2,v 3⟩
theorem control_exact (c : Control):unpack (pack c)=c:=by
  obtain ⟨m,a,b⟩:=c
  have h:(![modes.put m 0,modes.put m 1]:Fin 2→Bool)=modes.put m:=by funext i;fin_cases i <;>rfl
  change Control.mk (modes.get ![modes.put m 0,modes.put m 1]) a b=_
  rw [h,modes.exact]

structure Order where
  next : Control
  codeMove : Fin 3
  dataMove : Fin 3
  write : Option Bool

def walk (c : Control) (mode : Mode) (i j : Fin 3):Order:=⟨{c with mode:=mode},i,j,none⟩
def call (c : Control) (op : Op) (x : Bool):Order:=
  ⟨⟨.back,if op=.loadA then x else c.a,if op=.loadB then x else c.b⟩,2,1,match op with
  | .write lut=>some (truth lut c.a c.b)
  | _=>none⟩
def home : Control:=⟨.head,false,false⟩

def rule (c : Control) (s : Sym) (x origin_ : Bool):Option Order:=match c.mode,s with
  | .head,.begin=>some (walk c .forward 2 1)
  | .head,_=>if x then none else some (walk c .done 0 1)
  | .forward,.tick=>some (walk c .forward 2 2)
  | .forward,.call (.plain op)=>some (call c op x)
  | .forward,_=>none
  | .back,_=>if origin_ then some (walk c .head 1 1) else some (walk c .back 1 0)
  | .done,s=>if s=empty then some ⟨home,2,1,none⟩ else some (walk c .done 0 1)

def ramCell (m : ℤ→Bool) (z : ℤ) (h : Fin 7):Bool:=if h=0 then m z else decide (h=1 ∧ z=0)
structure Image where
  c : Control
  pc : ℤ
  ptr : ℤ
  m : ℤ→Bool

def frame (f : ℤ→Sym) (s : Image):Config 4 2 7:=
  ⟨pack s.c,![s.pc,s.ptr],![fun z=>Printer.symbol (f z),ramCell s.m]⟩
def action (v : Query 4 2 7→Bool) (r : Order):Action 4 2 7:=
  ⟨pack r.next,fun t h=>if t=1 ∧ h=0 then r.write.getD (v (.inr (1,0))) else v (.inr (t,h)),![r.codeMove,r.dataMove]⟩
def table (v : Query 4 2 7→Bool):Option (Action 4 2 7):=
  (rule (unpack (v ∘ Sum.inl)) (alphabet.get (fun h=>v (.inr (0,h)))) (v (.inr (1,0))) (v (.inr (1,1)))).map (action v)
def hardware:Machine 4 2 7:=⟨Vector.ofFn (fun i=>table (decodeKey i))⟩

theorem selected (f : ℤ→Sym) (s : Image):hardware.table.get (code (read (frame f s)))=
    (rule s.c (f s.pc) (s.m s.ptr) (decide (s.ptr=0))).map (action (read (frame f s))):=by
  change (Vector.ofFn _)[(code (read (frame f s))).val]=_
  rw [Vector.getElem_ofFn,decode_code]
  change (rule (unpack (pack s.c)) (alphabet.get (Printer.symbol (f s.pc))) (s.m s.ptr) (ramCell s.m s.ptr 1)).map _=_
  rw [control_exact,show alphabet.get (Printer.symbol (f s.pc))=f s.pc from alphabet.exact _]
  simp [ramCell]

def modify (m : ℤ→Bool) (z : ℤ) : Option Bool→ℤ→Bool
  | none=>m
  | some b=>Function.update m z b
def after (s : Image) (r : Order):Image:=
  ⟨r.next,s.pc+displacement r.codeMove,s.ptr+displacement r.dataMove,modify s.m s.ptr r.write⟩

theorem changes (f : ℤ→Sym) (s : Image) (r : Order):
    applyAction (action (read (frame f s)) r) (frame f s)=frame f (after s r):=by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i;fin_cases i <;>rfl
  · funext i z h;fin_cases i
    · change (if z=s.pc then Printer.symbol (f s.pc) h else Printer.symbol (f z) h)=_
      by_cases a:z=s.pc <;>simp [a,after]
    · change (if z=s.ptr then if (1:Fin 2)=1 ∧ h=0 then r.write.getD (s.m s.ptr) else ramCell s.m s.ptr h else ramCell s.m z h)=ramCell (modify s.m s.ptr r.write) z h
      cases op:r.write <;>by_cases pos:z=s.ptr <;>by_cases lane:h=0 <;>simp [pos,lane,ramCell,modify,Function.update_apply]

abbrev Travel (f : ℤ→Sym) (s t : Image) (ticks : ℕ):Prop:=run hardware (frame f s) ticks=frame f t

set_option maxRecDepth 8192 in
theorem one (f : ℤ→Sym) (s : Image) (r : Order) (h:rule s.c (f s.pc) (s.m s.ptr) (decide (s.ptr=0))=some r):
    Travel f s (after s r) 1:=by
  change step hardware (frame f s)=_
  unfold step result
  have rule_:hardware.table.get (code (read (frame f s)))=some (action (read (frame f s)) r):=by rw [selected,h];rfl
  have indexed:hardware.table[code (read (frame f s))]=some (action (read (frame f s)) r):=rule_
  rw [indexed];exact changes f s r

theorem halt (f : ℤ→Sym) (s : Image) (h:rule s.c (f s.pc) (s.m s.ptr) (decide (s.ptr=0))=none):
    hardware.table.get (code (read (frame f s)))=none:=by rw [selected,h];rfl

theorem trans {f : ℤ→Sym} {x y z : Image} {a b : ℕ} (p:Travel f x y a) (q:Travel f y z b):Travel f x z (a+b):=by
  change run _ _ (a+b)=_;rw [Sequential.run_add,p,q]

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay.one

