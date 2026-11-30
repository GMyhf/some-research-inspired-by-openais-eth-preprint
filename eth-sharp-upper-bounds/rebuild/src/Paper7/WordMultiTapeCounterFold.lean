import Paper7.WordMultiTapeCounterCompact
import Paper7.WordMultiTapeCursorHalt

/-! A read-only input head dispatches a fixed counter program for the
current symbol. Its numeric registers are true heads on origin-marked
tapes. The input head moves once when that symbol's program halts. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Fold
open Streaming

structure Compiler (Q X Z : Type) (q b : ℕ) where
  control : Alphabet Q q
  input : Alphabet (Option X) (b+1)
  output : Z→Fin (b+1)→Bool
  blank : Z
  entry : Q

def letters (b : ℕ) : Alphabet (Fin b→Bool) b:=⟨id,id,fun _=>rfl⟩

variable (A : Compiler Q X Z q b) (P : X→Program Q Z k)
def lift (r : Cursors.Rule Q Z k) (d : Fin 3) : Cursors.Rule Q Z (k+1):=⟨r.mode,Fin.lastCases d r.moves,r.emit⟩

def action (p : Q) (xs : Fin (k+1)→Fin (b+1)→Bool) : Cursors.Rule Q Z (k+1):=
  match A.input.get (xs (Fin.last k)) with
  | none=>⟨p,fun _=>1,none⟩
  | some x=>if stopped (P x p) then ⟨A.entry,Fin.lastCases 2 (fun _=>1),none⟩
    else lift (rule (P x) p (fun i=>xs i.castSucc 0)) 1

def driver : Cursors.Driver Q (Fin (b+1)→Bool) Z q (k+1) (b+1):=⟨A.control,letters _,A.output,A.blank,action A P⟩

def stop (_ : Q) (xs : Fin (k+1)→Fin (b+1)→Bool):=(A.input.get (xs (Fin.last k))).isNone

def machine:=Cursors.haltMachine (driver A P) (stop A)

def tapes (stream : ℤ→Option X) : Fin (k+1)→ℤ→Fin (b+1)→Bool:=
  Fin.lastCases (fun z=>A.input.put (stream z)) (fun _ z _=>origin z)

def state (p : ℤ) (s : State Q Z k) : Cursors.State Q Z (k+1):=
  ⟨s.pc,Fin.lastCases p (fun i=>(s.reg i:ℤ)),s.out⟩

def frame (stream : ℤ→Option X) (p : ℤ) (s : State Q Z k):=Cursors.frame (driver A P) (tapes A stream) (state p s)

theorem read_input (f : ℤ→Option X) (p : ℤ) (s : State Q Z k) :
    A.input.get (tapes A f (Fin.last k) ((state p s).heads (Fin.last k)))=f p:=by simp [tapes,state,A.input.exact]

theorem read_mark (f : ℤ→Option X) (p : ℤ) (s : State Q Z k) (i : Fin k) :
    tapes A f i.castSucc ((state p s).heads i.castSucc) 0=origin (s.reg i):=by simp [tapes,state]

theorem advance_lift (p : ℤ) (s : State Q Z k) (r : Cursors.Rule Q Z k) (t : State Q Z k)
    (eq : Cursors.advance (physical s) r=physical t) :
    Cursors.advance (state p s) (lift r 1)=state p t := by
  have e:=Cursors.State.mk.injEq .. |>.mp eq
  apply Cursors.State.mk.injEq .. |>.mpr
  refine ⟨e.1,?_,e.2.2⟩
  funext i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp [state,lift,displacement]
  · simpa [Cursors.advance,state,lift] using congrFun e.2.1 j

theorem live_step (f : ℤ→Option X) (p : ℤ) (s : State Q Z k) (x : X)
    (read_ : f p=some x) (live : stopped (P x s.pc)=false) :
    step (machine A P) (frame A P f p s)=frame A P f p (tick (P x) s) := by
  let S:=state p s
  let M:=driver A P
  let env:=tapes (k:=k) A f
  have active : stop A S.mode (fun i=>env i (S.heads i))=false:=by simp [stop,S,env,read_input,read_]
  have rule_ : M.transition S.mode (fun i=>env i (S.heads i))=lift (rule (P x) s.pc (fun i=>origin (s.reg i))) 1:=by
    simp only [M,driver,action,S,env,read_input,read_,show (state p s).mode=s.pc from rfl,live,Bool.false_eq_true,↓reduceIte,read_mark]
  have next:=Cursors.active_one M (stop A) env S active
  rw [rule_] at next
  exact next.trans (congrArg (Cursors.frame M env) (advance_lift _ _ _ _ (advanced (P x) s)))

theorem end_step (f : ℤ→Option X) (p : ℤ) (s : State Q Z k) (x : X)
    (read_ : f p=some x) (halt : stopped (P x s.pc)=true) :
    step (machine A P) (frame A P f p s)=frame A P f (p+1) {s with pc:=A.entry} := by
  let S:=state p s
  let M:=driver A P
  let env:=tapes (k:=k) A f
  have active : stop A S.mode (fun i=>env i (S.heads i))=false:=by simp [stop,S,env,read_input,read_]
  have rule_ : M.transition S.mode (fun i=>env i (S.heads i))=⟨A.entry,Fin.lastCases 2 (fun _=>1),none⟩:=by
    simp only [M,driver,action,S,env,read_input,read_,show (state p s).mode=s.pc from rfl,halt,↓reduceIte]
  have next:=Cursors.active_one M (stop A) env S active
  rw [rule_] at next
  apply next.trans
  apply congrArg (Cursors.frame M env)
  apply Cursors.State.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,List.append_nil _⟩
  funext i
  refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [S,state,displacement]

theorem eof (f : ℤ→Option X) (p : ℤ) (s : State Q Z k) (no : f p=none) :
    (machine A P).table.get (code (read (frame A P f p s)))=none := by
  apply Cursors.inactive
  simp [stop,read_input,no]

end Paper7.WordSimulation.MultiTape.CounterCode.Fold
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Fold.live_step
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Fold.end_step
