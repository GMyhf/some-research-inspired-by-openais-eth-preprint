import Paper7.QuadraticVerifierPhysicalRelayEvents
import Paper7.QuadraticVerifierPhysicalReplayFamily

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Loader
open WordSimulation.MultiTape CircuitLanguages

def port : Event→Fin 3 | .dimension=>0 | .rank=>1 | .data _=>2
def value : Event→Bool | .data b=>b | _=>true
def channel (i : Fin 3):Fin 8:=if i=2 then 0 else 7
def extract (i : Fin 3) (xs : List Event):List Bool:=xs.filterMap (fun e=>if port e=i then some (value e) else none)
def positions (xs : List Event) (i : Fin 3):ℤ:=(extract i xs).length
def contents (xs : List Event) (i : Fin 3):ℤ→Bool:=NativeBinary.memory (extract i xs)

inductive Mode where | start | front | frontBit (x : Bool) | back | backBit (x : Bool) deriving DecidableEq
def pack : Mode→Fin 3→Bool
  | .start=>![false,false,false] | .front=>![true,false,false] | .back=>![false,true,false]
  | .frontBit x=>![false,x,true] | .backBit x=>![true,x,true]
def unpack (s : Fin 3→Bool):Mode:=if s 2 then if s 0 then .backBit (s 1) else .frontBit (s 1)
  else if s 0 then .front else if s 1 then .back else .start
theorem mode_exact (c : Mode):unpack (pack c)=c:=by cases c <;>rfl

structure Image where
  mode : Mode
  at_ : ℤ
  ptr : Fin 3→ℤ
  bank : Fin 3→ℤ→Bool
  marked : Bool

def letter (xs : List Event) (z : ℤ) (h : Fin 8):Bool:=
  if h=0 then Relativized.RawWriter.sourceCell (Fields.word (binary xs)) z 0 else if h=1 then Relativized.RawWriter.sourceCell (Fields.word (binary xs)) z 1 else false
def medium (s : Image) (i : Fin 3) (z : ℤ) (h : Fin 8):Bool:=
  if h=channel i then s.bank i z else s.marked && decide (i=2 ∧ h=1 ∧ z=0)
def frame (xs : List Event) (s : Image):Config 3 4 8:=
  ⟨pack s.mode,Fin.cases s.at_ s.ptr,Fin.cases (letter xs) (medium s)⟩

structure Order where
  next : Mode
  src : Fin 3
  motion : Fin 3→Fin 3
  output : Option Event
  mark : Bool

def walk (c : Mode) (d : Fin 3):Order:=⟨c,d,fun _=>1,none,false⟩
def forward (e : Event):Order:=⟨.front,2,fun i=>if i=port e then 2 else 1,some e,false⟩
def backward (e : Event):Order:=⟨.back,0,fun i=>if i=port e then 0 else 1,none,false⟩
def begin_:Order:=⟨.front,1,fun _=>1,none,true⟩
def rule (c : Mode) (on b : Bool):Option Order:=match c with
  | .start=>some begin_
  | .front=>if on then some (walk (.frontBit b) 2) else some (walk .back 0)
  | .frontBit a=>some (forward (event a b))
  | .back=>if on then some (walk (.backBit b) 0) else none
  | .backBit a=>some (backward (event b a))

def written (m : Fin 3→ℤ→Bool) (h : Fin 3→ℤ) (e : Option Event) (i : Fin 3) (z : ℤ):Bool:=
  match e with | none=>m i z | some a=>if i=port a ∧ z=h i then value a else m i z
def next (s : Image) (r : Order):Image:=
  ⟨r.next,s.at_+displacement r.src,fun i=>s.ptr i+displacement (r.motion i),written s.bank s.ptr r.output,s.marked || r.mark⟩
def store (v : Query 3 4 8→Bool) (r : Order) (i : Fin 3) (h : Fin 8):Bool:=
  if i=2 ∧ h=1 ∧ r.mark=true then true else
    match r.output with | none=>v (.inr (i.succ,h)) | some e=>if i=port e ∧ h=channel i then value e else v (.inr (i.succ,h))
def action (v : Query 3 4 8→Bool) (r : Order):WordSimulation.MultiTape.Action 3 4 8:=
  ⟨pack r.next,Fin.cases (fun h=>v (.inr (0,h))) (store v r),Fin.cases r.src r.motion⟩
def table (v : Query 3 4 8→Bool):Option (WordSimulation.MultiTape.Action 3 4 8):=(rule (unpack (v ∘ Sum.inl)) (v (.inr (0,1))) (v (.inr (0,0)))).map (action v)
def hardware:Machine 3 4 8:=⟨Vector.ofFn (fun i=>table (decodeKey i))⟩
def occupied (xs : List Event) (z : ℤ):=Relativized.RawWriter.sourceCell (Fields.word (binary xs)) z 1
def signal (xs : List Event) (z : ℤ):=Relativized.RawWriter.sourceCell (Fields.word (binary xs)) z 0

theorem fetched (xs : List Event) (s : Image):hardware.table.get (code (WordSimulation.MultiTape.read (frame xs s)))=
    (rule s.mode (occupied xs s.at_) (signal xs s.at_)).map (action (WordSimulation.MultiTape.read (frame xs s))):=by
  change (Vector.ofFn _)[(code (WordSimulation.MultiTape.read (frame xs s))).val]=_
  rw [Vector.getElem_ofFn,decode_code]
  change (rule (unpack (pack s.mode)) (letter xs s.at_ 1) (letter xs s.at_ 0)).map _=_
  rw [mode_exact];rfl

theorem cell (s : Image) (r : Order) (xs : List Event) (i : Fin 3) (z : ℤ) (h : Fin 8)
    (origin_:r.mark=true→s.ptr 2=0):
    (if z=s.ptr i then store (WordSimulation.MultiTape.read (frame xs s)) r i h else medium s i z h)=medium (next s r) i z h:=by
  have selected:WordSimulation.MultiTape.read (frame xs s) (.inr (i.succ,h))=medium s i (s.ptr i) h:=by simp [WordSimulation.MultiTape.read,frame]
  by_cases at_:z=s.ptr i <;>by_cases lane:h=channel i <;>by_cases dst:i=2 <;>by_cases mark:r.mark=true
  all_goals cases out_:r.output
  all_goals try (rename_i e;by_cases send:i=port e)
  all_goals simp_all [store,medium,next,written,channel]

theorem moved (xs : List Event) (s : Image) (r : Order) (origin_:r.mark=true→s.ptr 2=0):
    applyAction (action (WordSimulation.MultiTape.read (frame xs s)) r) (frame xs s)=frame xs (next s r):=by
  apply Config.mk.injEq .. |>.mpr;refine ⟨rfl,?_,?_⟩
  · funext i;cases i using Fin.cases with
    | zero=>rfl
    | succ i=>simp [frame,action,next]
  · funext i z h;cases i using Fin.cases with
    | zero=>
      change (if z=s.at_ then letter xs s.at_ h else letter xs z h)=letter xs z h
      by_cases e:z=s.at_ <;>simp [e]
    | succ i=>simpa only [action,frame,Fin.cases_succ,applyAction] using cell s r xs i z h origin_

abbrev Travel (xs : List Event) (a b : Image) (t : ℕ):Prop:=run hardware (frame xs a) t=frame xs b
theorem one (xs : List Event) (s : Image) (r : Order)
    (h:rule s.mode (occupied xs s.at_) (signal xs s.at_)=some r) (origin_:r.mark=true→s.ptr 2=0):
    Travel xs s (next s r) 1:=by
  change step hardware (frame xs s)=_;unfold step result
  have get:hardware.table[code (WordSimulation.MultiTape.read (frame xs s))]=some (action (WordSimulation.MultiTape.read (frame xs s)) r):=by
    change hardware.table.get _=_;rw [fetched,h];rfl
  rw [get];exact moved xs s r origin_
theorem trans {xs : List Event} {a b c : Image} {u v : ℕ} (p:Travel xs a b u) (q:Travel xs b c v):Travel xs a c (u+v):=by
  change run _ _ (u+v)=_;rw [Sequential.run_add,p,q]

end Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Loader
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Loader.one

