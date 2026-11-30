import Paper7.WordMultiTapeCursors

/-! A finite counter program uses one origin-marked work tape per unary
register and an append-only output tape. Increment and decrement move only
the selected head by one. A halt is an actual absent transition. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode
open Streaming

inductive Instr (Q Z : Type) (k : ℕ) where
  | halt
  | jump (next : Q)
  | inc (i : Fin k) (next : Q)
  | dec (i : Fin k) (next : Q)
  | ifZero (i : Fin k) (yes no : Q)
  | emit (x : Z) (next : Q)

abbrev Program (Q Z : Type) (k : ℕ) := Q→Instr Q Z k

structure State (Q Z : Type) (k : ℕ) where
  pc : Q
  reg : Fin k→ℕ
  out : List Z

def update (r : Fin k→ℕ) (i : Fin k) (n : ℕ) := fun j=>if j=i then n else r j

def tick (P : Program Q Z k) (s : State Q Z k) : State Q Z k :=
  match P s.pc with
  | .halt=>s
  | .jump t=>{s with pc:=t}
  | .inc i t=>⟨t,update s.reg i (s.reg i+1),s.out⟩
  | .dec i t=>⟨t,update s.reg i (s.reg i-1),s.out⟩
  | .ifZero i t u=>{s with pc:=if s.reg i=0 then t else u}
  | .emit x t=>⟨t,s.reg,s.out++[x]⟩

def eval (P : Program Q Z k) (s : State Q Z k) : ℕ→State Q Z k
  | 0=>s
  | n+1=>tick P (eval P s n)

def origin (z : ℤ) : Bool := decide (z=0)

def marks (b : ℕ) : Alphabet Bool (b+1) where
  put x _:=x
  get f:=f 0
  exact _:=rfl

def rule (P : Program Q Z k) (p : Q) (mark : Fin k→Bool) : Cursors.Rule Q Z k :=
  match P p with
  | .halt=>⟨p,fun _=>1,none⟩
  | .jump t=>⟨t,fun _=>1,none⟩
  | .inc i t=>⟨t,fun j=>if j=i then 2 else 1,none⟩
  | .dec i t=>⟨t,fun j=>if j=i ∧ mark i=false then 0 else 1,none⟩
  | .ifZero i t u=>⟨if mark i then t else u,fun _=>1,none⟩
  | .emit x t=>⟨t,fun _=>1,some x⟩

structure Compiler (Q Z : Type) (q b : ℕ) where
  control : Alphabet Q q
  write : Z→Fin (b+1)→Bool
  blank : Z

def driver (A : Compiler Q Z q b) (P : Program Q Z k) : Cursors.Driver Q Bool Z q k (b+1) :=
  ⟨A.control,marks b,A.write,A.blank,rule P⟩

def physical (s : State Q Z k) : Cursors.State Q Z k := ⟨s.pc,fun i=>(s.reg i:ℤ),s.out⟩

def frame (A : Compiler Q Z q b) (P : Program Q Z k) (s : State Q Z k) :=
  Cursors.frame (driver A P) (fun _=>origin) (physical s)

def stopped : Instr Q Z k→Bool | .halt=>true | _=>false

def machine (A : Compiler Q Z q b) (P : Program Q Z k) : Machine q (k+1) (b+1) :=
  ⟨Vector.ofFn (fun i=>let v:=decodeKey i
    if stopped (P (A.control.get (v ∘ Sum.inl))) then none else some (Cursors.command (driver A P) v))⟩

theorem read_pc (A : Compiler Q Z q b) (P : Program Q Z k) (s : State Q Z k) :
    A.control.get (read (frame A P s) ∘ Sum.inl)=s.pc := A.control.exact s.pc

theorem table (A : Compiler Q Z q b) (P : Program Q Z k) (s : State Q Z k) :
    (machine A P).table[code (read (frame A P s))]=
      if stopped (P s.pc) then none else some (Cursors.command (driver A P) (read (frame A P s))) := by
  change (Vector.ofFn _)[(code (read (frame A P s))).val]=_
  rw [Vector.getElem_ofFn,decode_code]
  dsimp only
  rw [read_pc]

theorem advanced (P : Program Q Z k) (s : State Q Z k) :
    Cursors.advance (physical s) (rule P s.pc (fun i=>origin (s.reg i)))=physical (tick P s) := by
  cases h : P s.pc with
  | halt=>simp [rule,h,Cursors.advance,physical,tick,displacement]
  | jump=>simp [rule,h,Cursors.advance,physical,tick,displacement]
  | ifZero i yes no=>simp [rule,h,Cursors.advance,physical,tick,displacement,origin]
  | emit=>simp [rule,h,Cursors.advance,physical,tick,displacement]
  | inc i t=>
    simp only [rule,h,Cursors.advance,physical,tick,Option.toList_none,List.append_nil,Cursors.State.mk.injEq,true_and,and_true]
    funext j
    by_cases e : j=i <;> simp [e,update,displacement]
  | dec i t=>
    simp only [rule,h,Cursors.advance,physical,tick,Option.toList_none,List.append_nil,Cursors.State.mk.injEq,true_and,and_true]
    funext j
    by_cases e : j=i
    · subst j
      by_cases z : s.reg i=0 <;> simp [z,update,displacement,origin]
      omega
    · simp [e,update,displacement]

theorem one (A : Compiler Q Z q b) (P : Program Q Z k) (s : State Q Z k) :
    step (machine A P) (frame A P s)=frame A P (tick P s) := by
  cases h : stopped (P s.pc) with
  | true=>
    have e : P s.pc=.halt:=by cases eq : P s.pc <;> simp_all [stopped]
    have stop : (machine A P).table[code (read (frame A P s))]=none:=by rw [table,h];rfl
    rw [MultiTape.halted _ _ stop,tick,e]
  | false=>
    let M:=driver A P
    let C:=frame A P s
    have same : step (machine A P) C=step (Cursors.machine M) C:=by
      have a := table A P s
      have b : (Cursors.machine M).table[code (read C)]=some (Cursors.command M (read C)) := by
        change (Vector.ofFn _)[(code (read C)).val]=_
        rw [Vector.getElem_ofFn,decode_code]
      unfold step result
      change applyAction (((machine A P).table[code (read (frame A P s))]).getD _) _=_
      rw [a,h,b]
      rfl
    rw [same]
    change step (Cursors.machine M) (Cursors.frame M (fun _=>origin) (physical s))=_
    rw [Cursors.one]
    exact congrArg (Cursors.frame M (fun _=>origin)) (advanced P s)

theorem execute (A : Compiler Q Z q b) (P : Program Q Z k) (s : State Q Z k) (n : ℕ) :
    run (machine A P) (frame A P s) n=frame A P (eval P s n) := by
  induction n with
  | zero=>rfl
  | succ n ih=>change step _ (run _ _ n)=_;rw [ih,one];rfl

theorem eval_add (P : Program Q Z k) (s : State Q Z k) (n m : ℕ) :
    eval P s (n+m)=eval P (eval P s n) m := by
  induction m with | zero=>rfl | succ m ih=>exact congrArg (tick P) ih

end Paper7.WordSimulation.MultiTape.CounterCode
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.execute
