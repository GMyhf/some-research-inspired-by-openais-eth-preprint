import Paper7.CircuitOracleLanguage
import Mathlib.Tactic.FinCases

/-! A fixed two-tape oracle verifier writes a leading raw tag and
then physically copies its entire paired binary input. Both tapes use
the ordinary presence and digit tracks and unit head motion. -/

namespace Paper7.CircuitLanguages.Relativized.RawWriter
open WordSimulation.MultiTape ReductionLanguages
abbrev Key := Query 2 2 2
abbrev State := Config 2 2 2

def copying (b : Fin 2) := decide (b=0)
def stopped (bit : Bool) (b : Fin 2) := if b=0 then bit else true

def emit (v : Key→Bool) (digit advance : Bool) : Action 2 2 2 :=
  ⟨copying,fun j b => if j=0 then v (.inr (j,b)) else if b=0 then digit else true,
    fun j => if j=0 ∧ advance=false then 1 else 2⟩

def finish (v : Key→Bool) (b : Bool) : Action 2 2 2 :=
  ⟨stopped b,fun j d => v (.inr (j,d)),fun _ => 1⟩

def instruction (v : Key→Bool) : Command 2 2 :=
  if v (.inl 1) then .halt else if v (.inl 0) then
    if v (.inr (0,1)) then .localOp (emit v (v (.inr (0,0))) true)
    else .ask (finish v false) (finish v true)
  else .localOp (emit v false false)

def machine : Machine 2 2 where
  table := Vector.ofFn (fun i => instruction (decodeKey i))
  port := 1
  separate := by decide
  control _ := false
  accept := 0

theorem operation (s : State) : machine.command s=instruction (read s) := by
  change (Vector.ofFn (fun i => instruction (decodeKey i)))[(code (WordSimulation.MultiTape.read s)).val]=_
  rw [Vector.getElem_ofFn]
  exact congrArg instruction (decode_code _)

def sourceCell (x : Input) (z : ℤ) (b : Fin 2) := if z<0 then false else
  if h : z.toNat<x.1 then if b.val=0 then x.2 ⟨z.toNat,h⟩ else true else false

theorem start_tape (x : Input) (j : Fin 2) (z : ℤ) (b : Fin 2) :
    (machine.initial x).tape j z b=if j=0 then sourceCell x z b else false := by
  fin_cases j <;> simp [Machine.initial,WordSimulation.MultiTape.initial,initialCell,sourceCell,Machine.source,seedValue]
  all_goals split_ifs <;> simp_all

def copyingAt (x : Input) (t : ℕ) : State :=
  ⟨copying,fun j => if j=0 then t else (t:ℤ)+1,fun j z b => if j=0 then sourceCell x z b else
    if z=0 then decide (b≠0) else if 0<z ∧ z≤t then sourceCell x (z-1) b else false⟩

theorem first (x : Input) : applyAction (emit (read (machine.initial x)) false false) (machine.initial x)=copyingAt x 0 := by
  apply config_ext
  · rfl
  · funext j
    fin_cases j <;> rfl
  · funext j z b
    fin_cases j
    · change (if z=0 then (machine.initial x).tape 0 0 b else (machine.initial x).tape 0 z b)=sourceCell x z b
      by_cases zero : z=0 <;> simp [zero,start_tape]
    · change (if z=0 then (if b=0 then false else true) else (machine.initial x).tape 1 z b)=_
      have impossible : ¬(0<z ∧ z≤0) := by omega
      by_cases zero : z=0 <;> simp [zero,copyingAt,start_tape,impossible]

theorem copy_next (x : Input) (t : ℕ) (within : t<x.1) :
    let C := copyingAt x t
    applyAction (emit (read C) (read C (.inr (0,0))) true) C=copyingAt x (t+1) := by
  dsimp only
  apply config_ext
  · rfl
  · funext j
    fin_cases j <;> simp [copyingAt,applyAction,emit,displacement]
  · funext j z b
    fin_cases j
    · change (if z=(t:ℤ) then sourceCell x (t:ℤ) b else sourceCell x z b)=sourceCell x z b
      by_cases pos : z=(t:ℤ) <;> simp [pos]
    · change (if z=(t:ℤ)+1 then (if b=0 then sourceCell x (t:ℤ) 0 else true) else _) = _
      by_cases hit : z=(t:ℤ)+1
      · subst z
        have nz : (t:ℤ)+1≠0 := by omega
        have pos : (0:ℤ)<t+1 := by omega
        simp [copyingAt,nz,pos]
        fin_cases b <;> simp [sourceCell,within]
      · simp only [if_neg hit,copyingAt,Nat.cast_add,Nat.cast_one]
        have same : (0<z ∧ z≤(t:ℤ)+1) ↔ (0<z ∧ z≤(t:ℤ)) := by omega
        simp [same]

end Paper7.CircuitLanguages.Relativized.RawWriter
#print axioms Paper7.CircuitLanguages.Relativized.RawWriter.first
#print axioms Paper7.CircuitLanguages.Relativized.RawWriter.copy_next
