import Paper7.WordMultiTapeCursorHalt
import Paper7.WordMultiTapeComposition

/-! Read an ordinary most-significant-bit-first word into a physical unary
counter head. Doubling and restoring the counter use real unit movements. -/
namespace Paper7.WordSimulation.MultiTape.BinaryLoader
open Streaming

inductive Mode where
  | read | down (bit : Bool) | second (bit : Bool) | restore (bit : Bool)
  deriving DecidableEq

def control : Alphabet Mode 3 where
  put m:=match m with
    | .read=>![false,false,false]
    | .down b=>![true,false,b]
    | .second b=>![false,true,b]
    | .restore b=>![true,true,b]
  get f:=if f 0 then (if f 1 then .restore (f 2) else .down (f 2))
    else if f 1 then .second (f 2) else .read
  exact m:=by cases m <;> rfl

abbrev Letter := Fin 2→Bool

def letter : Alphabet Letter 2 := ⟨id,id,fun _=>rfl⟩

def rule : Mode→(Fin 3→Letter)→Cursors.Rule Mode Bool 3
  | .read,s=>⟨.down (s 0 0),![1,1,1],none⟩
  | .down b,s=>if s 1 0 then ⟨.restore b,![1,1,1],none⟩ else ⟨.second b,![1,0,2],none⟩
  | .second b,_=>⟨.down b,![1,1,2],none⟩
  | .restore b,s=>if s 2 0 then ⟨.read,![2,if b then 2 else 1,1],none⟩
    else ⟨.restore b,![1,2,0],none⟩

def driver : Cursors.Driver Mode Letter Bool 3 3 2 :=
  ⟨control,letter,fun b _=>b,false,rule⟩

def stop : Mode→(Fin 3→Letter)→Bool
  | .read,s=>!(s 0 1)
  | _,_=>false

def machine : Machine 3 4 2 := Cursors.haltMachine driver stop

def input (xs : List Bool) (z : ℤ) : Letter :=
  if z<0 then fun _=>false else
    match xs[z.toNat]? with
    | none=>fun _=>false
    | some b=>![b,true]

def tapes (xs : List Bool) (i : Fin 3) (z : ℤ) : Letter :=
  if i=0 then input xs z else fun _=>decide (z=0)

structure State where
  mode : Mode
  pos : ℕ
  count : ℕ
  scratch : ℕ

def physical (s : State) : Cursors.State Mode Bool 3 :=
  ⟨s.mode,![(s.pos:ℤ),(s.count:ℤ),(s.scratch:ℤ)],[]⟩

def config (xs : List Bool) (s : State) : Config 3 4 2 :=
  Cursors.frame driver (tapes xs) (physical s)

def tick (xs : List Bool) (s : State) : State := match s.mode with
  | .read=>match xs[s.pos]? with
    | none=>s
    | some b=>{s with mode:=.down b}
  | .down b=>if s.count=0 then {s with mode:=.restore b}
    else {s with mode:=.second b,count:=s.count-1,scratch:=s.scratch+1}
  | .second b=>{s with mode:=.down b,scratch:=s.scratch+1}
  | .restore b=>if s.scratch=0 then {s with mode:=.read,pos:=s.pos+1,count:=s.count+b.toNat}
    else {s with count:=s.count+1,scratch:=s.scratch-1}

theorem at_source (xs : List Bool) (s : State) :
    tapes xs 0 ((physical s).heads 0)=
      (match xs[s.pos]? with | none=>fun _=>false | some b=>![b,true]) := by
  simp [tapes,input,physical]

theorem at_count (xs : List Bool) (s : State) :
    tapes xs 1 ((physical s).heads 1)=(fun _=>decide (s.count=0)) := by
  simp [tapes,physical]

theorem at_scratch (xs : List Bool) (s : State) :
    tapes xs 2 ((physical s).heads 2)=(fun _=>decide (s.scratch=0)) := by
  simp [tapes,physical]

theorem reads_stop (xs : List Bool) (s : State) :
    stop s.mode (fun i=>tapes xs i ((physical s).heads i))=
      (match s.mode with | .read=>(xs[s.pos]?).isNone | _=>false) := by
  cases s.mode <;> simp [stop,at_source]
  cases xs[s.pos]? <;> rfl

theorem advance_exact (xs : List Bool) (s : State)
    (active : stop s.mode (fun i=>tapes xs i ((physical s).heads i))=false) :
    Cursors.advance (physical s) (rule s.mode (fun i=>tapes xs i ((physical s).heads i)))=
      physical (tick xs s) := by
  cases s with
  | mk m p n t=>
    cases m with
    | read=>
      rw [reads_stop] at active
      cases hit:xs[p]? with
      | none=>simp [hit] at active
      | some b=>
        simp only [rule,at_source,hit]
        simp [Cursors.advance,physical,tick,hit,displacement]
        funext i
        fin_cases i <;> simp
    | down b=>
      simp only [rule,at_count]
      by_cases zero:n=0
      · simp [zero,Cursors.advance,physical,tick,displacement]
        funext i
        fin_cases i <;> simp
      · simp only [zero,decide_false,Bool.false_eq_true,↓reduceIte,Cursors.advance,physical,tick,
          Option.toList_none,List.append_nil,Cursors.State.mk.injEq,true_and,and_true]
        funext i
        fin_cases i <;> simp [displacement]
        omega
    | second b=>
      simp only [rule,Cursors.advance,physical,tick,Option.toList_none,List.append_nil,
        Cursors.State.mk.injEq,true_and,and_true]
      funext i
      fin_cases i <;> simp [displacement]
    | restore b=>
      simp only [rule,at_scratch]
      by_cases zero:t=0
      · simp only [zero,decide_true,↓reduceIte,Cursors.advance,physical,tick,Option.toList_none,
          List.append_nil,Cursors.State.mk.injEq,true_and,and_true]
        funext i
        fin_cases i <;> cases b <;> simp [displacement]
      · simp only [zero,decide_false,Bool.false_eq_true,↓reduceIte,Cursors.advance,physical,tick,
          Option.toList_none,List.append_nil,Cursors.State.mk.injEq,true_and,and_true]
        funext i
        fin_cases i <;> simp [displacement]
        omega

theorem one (xs : List Bool) (s : State) : step machine (config xs s)=config xs (tick xs s) := by
  cases active:stop s.mode (fun i=>tapes xs i ((physical s).heads i)) with
  | false=>
    rw [show step machine (config xs s)=_ from Cursors.active_one driver stop (tapes xs) (physical s) active]
    exact congrArg (Cursors.frame driver (tapes xs)) (advance_exact xs s active)
  | true=>
    have halted:(machine).table[code (read (config xs s))]=none:=Cursors.inactive driver stop (tapes xs) (physical s) active
    rw [MultiTape.halted _ _ halted]
    rw [reads_stop] at active
    cases eq:s.mode <;> simp only [eq] at active
    · cases hit:xs[s.pos]? <;> simp_all [tick]
    all_goals cases active

def eval (xs : List Bool) (s : State) : ℕ→State
  | 0=>s | t+1=>tick xs (eval xs s t)

theorem run_exact (xs : List Bool) (s : State) (t : ℕ) :
    run machine (config xs s) t=config xs (eval xs s t) := by
  induction t with
  | zero=>rfl
  | succ t ih=>rw [run,ih,one];rfl

#print axioms run_exact
end Paper7.WordSimulation.MultiTape.BinaryLoader
