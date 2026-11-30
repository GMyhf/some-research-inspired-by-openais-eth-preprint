import ClauseScheduleTally
import CanonicalDimensionsPrints

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl.Files
open Paper7.NativePublicNumbers (logarithm_from)
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter

def occurrenceCap (scaleConstant k n : Nat) :=
  4*(scaleConstant*(Nat.clog 2 n+1)^2)^(k-1)

private def many {r : Nat} (x : Term r) : Nat → Term r
  | 0 => .constant 1
  | j+1 => (many x j).times x

private theorem many_eval {r : Nat} (x : Term r) (j : Nat) (v : Fin r → Nat) :
    (many x j).eval v = (x.eval v)^j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [many,Term.times_value,ih,pow_succ]

theorem print_occurrence_cap {α : Type} (raw : α→Word)
    (n : α→Nat) (hn : ∀ s,0<n s) (nPrinter : Prints raw (fun s=>tally (n s)))
    (scaleConstant k : Nat) :
    Prints raw (fun s=>tally (occurrenceCap scaleConstant k (n s))) := by
  let q (x : α) (_ : Fin 1) := Nat.clog 2 (n x)
  let E : Term 1 := (Term.constant 4 : Term 1).times
    (many ((Term.constant scaleConstant : Term 1).times (many ((Term.var 0 : Term 1).plus (.constant 1)) 2)) (k-1))
  have l : Prints raw (fun s=>tally (Nat.clog 2 (n s))) :=
    logarithm_from raw n hn nPrinter
  apply (term raw (by decide : 1≤252) q (fun i=>l) E).congr
  intro s
  apply congrArg tally
  unfold E occurrenceCap
  rw [Term.times_value,many_eval,Term.times_value,many_eval]
  rfl

#print axioms print_occurrence_cap
end SharpETH.GeneralSender.ClauseBank


