import ClauseScheduleTally
import Paper7.NativeDfsLeafMaskFile

namespace SharpETH.GeneralSender.TannerBits
open Paper7 NativeDfsControl.Files
open Paper7.NativePublicNumbers (quotient_from)
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter

def ones (x : Word) : Nat := (x.filter id).length

theorem tally_ones : Prints (fun x : Word=>x) (fun x=>tally (ones x)) := by
  apply (substitute (fun x : Word=>x) (fun b=>if b then [true] else [])).congr
  intro x
  induction x with
  | nil => rfl
  | cons b x ih =>
    cases b <;> simp [ones,tally,List.replicate_succ] at ih ⊢ <;> assumption

private theorem arith {α : Type} (raw : α→Word) (x y : α→Nat)
    (X : Prints raw (fun q=>tally (x q))) (Y : Prints raw (fun q=>tally (y q)))
    (p : Term 2) : Prints raw (fun q=>tally (p.eval (![x q,y q]))) := by
  apply term raw (by decide : 2≤252) (fun q=>![x q,y q]) _ p
  intro j
  fin_cases j
  · exact X
  · exact Y

/-- Read actual bits, produce a single bit of parity. Working unary
counters represent Hamming weight only, never the numeric candidate. -/
theorem actual_word_parity :
    Prints (fun x : Word=>x) (fun x=>[decide (ones x%2=1)]) := by
  let raw := fun x : Word=>x
  let q (x : Word) := ones x/2
  have two : Prints raw (fun _=>tally 2) := constant _ _
  have qp : Prints raw (fun x=>tally (q x)) :=
    quotient_from raw ones (fun _=>2) (fun _=>Nat.zero_lt_succ 1) tally_ones two
  have rem_ := arith raw ones q tally_ones qp ((Term.var 0 : Term 2).minus ((Term.var 1).plus (.var 1)))
  have rest : Prints raw (fun x=>tally (ones x%2)) := by
    apply rem_.congr
    intro x
    apply congrArg tally
    change ones x-(q x+q x)=ones x%2
    have j := Nat.mod_add_div (ones x) 2
    dsimp [q]
    omega
  apply (rest.ifEmpty (constant raw [false]) (constant raw [true])).congr
  intro x
  have bound := Nat.mod_lt (ones x) (by decide : 0<2)
  change (if (tally (ones x%2)).length=0 then [false] else [true])
    = [decide (ones x%2=1)]
  by_cases h : ones x%2=0
  · simp [h,tally]
  · have yes : ones x%2=1 := by omega
    simp [yes,tally]

#print axioms tally_ones
#print axioms actual_word_parity
end SharpETH.GeneralSender.TannerBits

