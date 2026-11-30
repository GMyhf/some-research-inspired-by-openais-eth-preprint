import Paper7.CircuitOracleCompactMarkLoop
import Paper7.WordMultiTapeCounterCopy

namespace Paper7.CircuitLanguages.Relativized.Counter.MarkScan
open Preparation Control WordSimulation.MultiTape CounterCode CounterCode.Stmt

def Bank.consume (s : Bank) (n : ℕ):Bank:={s with remaining:=s.remaining-n}
@[simp] theorem consume_zero (s : Bank):s.consume 0=s:=by cases s;rfl
theorem consume_add (s : Bank) (n m : ℕ):(s.consume n).consume m=s.consume (n+m):=by simp [Bank.consume,Nat.sub_sub]
def marked (m : Mark) (xs : Word):=xs.flatMap (cell m)
def literal:ℕ→Piece 13 | 0=>idle | n+1=>(step .literal {}).thenDo (literal n)
theorem literals (xs : Word) (s : Bank):Reads (literal xs.length) xs s (s.consume xs.length) (marked .literal xs) (6*xs.length+1):=by
  induction xs generalizing s with
  | nil=>simpa only [List.length_nil,consume_zero,Nat.mul_zero,Nat.zero_add] using waited s
  | cons b xs ih=>
    have one_:=one .literal {} b s
    change Reads _ [b] s (s.consume 1) _ 5 at one_
    have both:=join one_ (ih (s.consume 1))
    rw [consume_add] at both
    simpa only [List.length_cons,literal,List.singleton_append,marked,List.flatMap_cons,Nat.mul_succ,Nat.add_comm 1 xs.length,
      show 5+1+(6*xs.length+1)=6*xs.length+6+1 by omega] using both

def load:Piece 13:=.arith (copyAdd 10 0 1)
theorem loaded (s : Bank) (hf:s.field=0):Reads load [] s {s with field:=s.width} [] (7*s.width+2):=by
  apply arith
  intro o
  let a:Store Bool 13:=⟨registers s,o⟩
  have copy_:=copied a (10:Fin 13) 0 1 (by decide) (by decide) (by decide) rfl
  have eq:a.set 0 (a.reg 0+a.reg 10)=⟨registers {s with field:=s.width},o⟩:=by
    apply Store.extensional
    · intro i;fin_cases i <;>simp +decide [a,Store.set,update,registers,hf]
    · rfl
  rw [eq] at copy_;exact copy_

def moving (m : Mark):=step m {field:=.left}
def following (m : Mark):=loopPiece (running 0) (moving m)
theorem following_run (m : Mark) (xs : Word) (s : Bank) (hf:s.field=xs.length):
    Reads (following m) xs s {(s.consume xs.length) with field:=0} (marked m xs) (7*xs.length):=by
  induction xs generalizing s with
  | nil=>
    have eq:{(s.consume 0) with field:=0}=s:=by cases s;simp_all [Bank.consume]
    change Reads (following m) [] s {(s.consume 0) with field:=0} [] 0
    rw [eq];exact ended 0 _ _ (by simpa +decide [registers] using hf)
  | cons b xs ih=>
    have t:=one m {field:=.left} b s
    let v:Bank:={(s.consume 1) with field:=xs.length}
    have after:Edits.apply {field:=.left} s=v:=by simp [Edits.apply,Move.nat,v,Bank.consume,hf]
    rw [after] at t
    have next:=ih v rfl
    have trace:=iter 0 (by change s.field≠0;rw [hf];simp) t next
    have end_:{(v.consume xs.length) with field:=0}={(s.consume (xs.length+1)) with field:=0}:=by
      unfold v Bank.consume;rw [Nat.sub_sub,Nat.add_comm 1]
    rw [end_] at trace
    simpa only [following,moving,List.length_cons,List.singleton_append,marked,List.flatMap_cons,Nat.mul_succ,Nat.add_comm 7 (7*xs.length)] using trace

def field (m e : Mark):=load.thenDo ((moving m).thenDo (following e))
def fieldMarks (m e : Mark):Word→Word | []=>[] | b::xs=>cell m b++marked e xs
theorem field_run (m e : Mark) (xs : Word) (s : Bank) (width:xs.length=s.width) (pos:0<s.width) (clear:s.field=0):
    Reads (field m e) xs s (s.consume xs.length) (fieldMarks m e xs) (14*s.width+9):=by
  cases xs with
  | nil=>simp only [List.length_nil] at width;omega
  | cons b xs=>
    have load_:=loaded s clear
    have first:=one m {field:=.left} b {s with field:=s.width}
    let v:Bank:={(s.consume 1) with field:=xs.length}
    have eq:Edits.apply {field:=.left} {s with field:=s.width}=v:=by
      simp only [Edits.apply,Move.nat,v,Bank.consume,←width,List.length_cons,Nat.add_sub_cancel]
    rw [eq] at first
    have rest:=following_run e xs v rfl
    have both:=join load_ (join first rest)
    have last:{(v.consume xs.length) with field:=0}=s.consume (xs.length+1):=by
      cases s;simp_all [v,Bank.consume,Nat.sub_sub,Nat.add_comm 1]
    rw [last] at both
    apply more (show Reads (field m e) (b::xs) s (s.consume (xs.length+1)) (fieldMarks m e (b::xs))
      (7*s.width+2+1+(5+1+7*xs.length)) from ?_) (by simp only [List.length_cons] at width;omega)
    simpa only [field,moving,List.nil_append,List.singleton_append,fieldMarks] using both

end Paper7.CircuitLanguages.Relativized.Counter.MarkScan
#print axioms Paper7.CircuitLanguages.Relativized.Counter.MarkScan.field_run

