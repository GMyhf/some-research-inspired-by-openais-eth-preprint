import BinarySparseCodeParameters
import Paper7.NativePublicNumberFiles
import Paper7.NativeDfsFileOperations

/-! Native scalar schedule derived from genuine measured m,B. The small
local multiplication combinator is the same construction as source CP74
NativePublicNumberArithmetic.mul, adapted to the available portable cone. -/
namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl.Files
open Paper7.NativePublicNumbers (logarithm_from)
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter
open ETHSharpOuter.BinaryCodeParams (logSize distanceDenom)

theorem clog_succ_eq_log_add (m : Nat) (positive : 0<m) :
    Nat.clog 2 (m+1) = Nat.log 2 m + 1 := by
  have two : 1 < 2 := by decide
  have high := Nat.lt_pow_succ_log_self two m
  have low := Nat.pow_log_le_self 2 (by omega : m≠0)
  have u : Nat.clog 2 (m+1) ≤ Nat.log 2 m+1 :=
    (Nat.clog_le_iff_le_pow two).2 (by simpa only [Nat.succ_eq_add_one] using high)
  have l : Nat.log 2 m < Nat.clog 2 (m+1) :=
    (Nat.lt_clog_iff_pow_lt two).2 (by omega)
  omega

private theorem mulTally {α : Type} (src : α→Word) (a b : α→Nat)
    (A : Prints src (fun s=>tally (a s))) (B : Prints src (fun s=>tally (b s))) :
    Prints src (fun s=>tally (a s*b s)) := by
  have z : Prints src (fun s=>tally (((Term.var 0).times (.var 1) : Term 2).eval (![a s,b s]))) := by
    apply term src (by decide : 2≤252) (fun s=>![a s,b s]) _ ((Term.var 0).times (.var 1))
    intro i
    fin_cases i
    · exact A
    · exact B
  apply z.congr
  intro s
  apply congrArg tally
  rw [Term.times_value]
  rfl

theorem actual_distance_tally {α : Type} (src : α→Word) (m B : α→Nat)
    (positive : ∀ s, 0<m s)
    (count : Prints src (fun s=>tally (m s)))
    (param : Prints src (fun s=>tally (B s))) :
    Prints src (fun s=>tally (distanceDenom (m s) (B s))) := by
  have cl := logarithm_from src (fun s=>m s+1) (fun _=>Nat.zero_lt_succ _) count.successor
  have log_ : Prints src (fun s=>tally (logSize (m s))) := by
    apply cl.congr
    intro s
    exact congrArg tally (clog_succ_eq_log_add (m s) (positive s))
  have bSq := mulTally src B B param param
  have lSq := mulTally src (fun s=>logSize (m s)) (fun s=>logSize (m s)) log_ log_
  have first := mulTally src (fun _=>20000) (fun s=>B s*B s)
    (constant src (tally 20000)) bSq
  have full := mulTally src (fun s=>20000*(B s*B s)) (fun s=>logSize (m s)*logSize (m s)) first lSq
  exact full.congr (fun s=>by simp [distanceDenom,pow_two])

#print axioms clog_succ_eq_log_add
#print axioms actual_distance_tally
end SharpETH.GeneralSender.ClauseBank
