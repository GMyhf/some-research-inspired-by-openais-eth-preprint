import Paper7.CircuitOracleRawRun

/-! Physical representation for uniform canonical-query printers.
Each nonnegative counter is a dedicated tape head counted from a
permanent origin marker. The source tape is read-only and every output
symbol occupies its own two-track cell on the ordinary query tape. -/

namespace Paper7.CircuitLanguages.Relativized.Counter
open WordSimulation.MultiTape

inductive Move where
  | left | stay | right
  deriving DecidableEq

def Move.code : Move→Fin 3
  | .left => 0 | .stay => 1 | .right => 2

def Move.int (m : Move) (z : ℤ) := z+displacement m.code
def Move.nat : Move→ℕ→ℕ
  | .left,n => n-1
  | .stay,n => n
  | .right,n => n+1

def Move.guarded (m : Move) (zero : Bool) := if m=.left ∧ zero then Move.stay else m

theorem moved (m : Move) (n : ℕ) : (m.guarded (decide (n=0))).int n=(m.nat n:ℤ) := by
  cases m <;> cases n <;> simp [Move.guarded,Move.int,Move.nat,Move.code,displacement]

structure Snap (r : ℕ) where
  value : Bool
  present : Bool
  zero : Fin r→Bool

structure Edit (r p : ℕ) where
  dest : Fin p
  input : Move
  counter : Fin r→Move
  emit : Option Bool

inductive Event (r p : ℕ) where
  | stop
  | move (e : Edit r p)
  | ask (no yes : Fin p)

structure Code (r p : ℕ) where
  first : Fin p
  accepting : Fin p
  fetch : Fin p→Snap r→Event r p

structure State (r p : ℕ) where
  pc : Fin p
  input : ℤ
  counter : Fin r→ℕ
  reversed : Word

def emit (b : Option Bool) (xs : Word) := match b with
  | none => xs
  | some v => v::xs

def edit (s : State r p) (e : Edit r p) : State r p :=
  ⟨e.dest,e.input.int s.input,fun j => (e.counter j).nat (s.counter j),emit e.emit s.reversed⟩

def snapshot (x : ReductionLanguages.Input) (s : State r p) : Snap r :=
  ⟨RawWriter.sourceCell x s.input 0,RawWriter.sourceCell x s.input 1,fun j => decide (s.counter j=0)⟩

def zeroState (c : Code r p) : State r p := ⟨c.first,0,fun _ => 0,[]⟩

def tick (c : Code r p) (x : ReductionLanguages.Input) (A : Word→Bool) (s : State r p) := match c.fetch s.pc (snapshot x s) with
  | .stop => s
  | .move e => edit s e
  | .ask no yes => {s with pc:=if A s.reversed.reverse then yes else no}

def steps (c : Code r p) (x : ReductionLanguages.Input) (A : Word→Bool) (s : State r p) : ℕ→State r p
  | 0 => s
  | n+1 => tick c x A (steps c x A s n)

def outTape : Word→ℤ→Fin 2→Bool
  | [],_,_ => false
  | b::bs,z,h => if z=(bs.length:ℤ) then if h=0 then b else true else outTape bs z h

theorem blank (w : Word) (z : ℤ) (large : (w.length:ℤ)≤z) (b : Fin 2) : outTape w z b=false := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have lt : (xs.length:ℤ)<z := by simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at large; omega
    rw [outTape,if_neg lt.ne']
    exact ih lt.le

theorem present (w : Word) (i : Fin w.length) : outTape w (i.val:ℤ) 1=true := by
  induction w with
  | nil => exact Fin.elim0 i
  | cons b bs ih =>
    rw [outTape]
    split
    · rfl
    · next miss =>
      have h : i.val<bs.length := by have hi := i.isLt; simp only [List.length_cons] at hi; omega
      exact ih ⟨_,h⟩

theorem digit (w : Word) (i : Fin w.length) : some (outTape w (i.val:ℤ) 0)=w.reverse[i.val]? := by
  induction w with
  | nil => exact Fin.elim0 i
  | cons b bs ih =>
    rw [outTape,List.reverse_cons]
    split
    · next eq =>
      have atEnd : i.val=bs.reverse.length := by simp; exact_mod_cast eq
      rw [atEnd,List.getElem?_append_right (by omega)]
      simp
    · next miss =>
      have h : i.val<bs.length := by have hi := i.isLt; simp only [List.length_cons] at hi; omega
      rw [List.getElem?_append_left (by simpa using h)]
      exact ih ⟨_,h⟩

def control (s : Fin p) : Fin (p+1)→Bool := Fin.cons true (fun j => decide (j=s))

def recover (c : Code r p) (f : Fin (p+1)→Bool) :=
  ((List.finRange p).find? (fun j => f j.succ)).getD c.first

theorem recover_control (c : Code r p) (s : Fin p) : recover c (control s)=s := by
  unfold recover
  cases hit : (List.finRange p).find? (fun j => control s j.succ) with
  | none =>
    have no := List.find?_eq_none.mp hit s (List.mem_finRange _)
    simp [control] at no
  | some i =>
    have yes := List.find?_some (p:=fun j : Fin p => control s j.succ) hit
    simpa [control] using yes

end Paper7.CircuitLanguages.Relativized.Counter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.digit
