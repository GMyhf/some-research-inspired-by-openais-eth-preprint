import ClauseTannerBits

namespace SharpETH.GeneralSender.TannerBits
open Paper7 NativeDfsControl.Files
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter

abbrev LimitWord := Nat × Word
def LimitWord.raw (s : LimitWord) := pair (tally s.1) s.2

/-- Source test 0 < weight < cut, strict at the stated outer cut.
Neither the weight nor a claim of smallness is an input field. -/
theorem actual_small_nonzero :
    Prints LimitWord.raw (fun s=>[decide (0<ones s.2 ∧ ones s.2<s.1)]) := by
  have r := copy LimitWord.raw
  have w : Prints LimitWord.raw (fun s=>tally (ones s.2)) := r.second.then_ (tally_ones.reindex Prod.snd)
  let motion : Term 2 := (Term.var 0).minus (.var 1)
  have size : Prints LimitWord.raw (fun s=>tally (motion.eval (![ones s.2+1,s.1]))) := by
    apply term LimitWord.raw (by decide : 2≤252) (fun s=>![ones s.2+1,s.1]) _ motion
    intro j
    fin_cases j
    · exact w.successor
    · exact r.first
  have exceeds : Prints LimitWord.raw (fun s=>tally (ones s.2+1-s.1)) := size
  have small := exceeds.ifEmpty (constant LimitWord.raw [true]) (constant LimitWord.raw [false])
  apply (w.ifEmpty (constant LimitWord.raw [false]) small).congr
  intro s
  change (if (tally (ones s.2)).length=0 then [false] else
    if (tally (ones s.2+1-s.1)).length=0 then [true] else [false]) = _
  have eq : ones s.2+1≤s.1 ↔ ones s.2<s.1 := Nat.succ_le_iff
  by_cases z : ones s.2=0
  · simp [z,tally]
  · have pos : 0<ones s.2 := Nat.pos_of_ne_zero z
    by_cases h : ones s.2<s.1 <;> simp [z,pos,tally,Nat.sub_eq_zero_iff_le,eq,h]

#print axioms actual_small_nonzero
end SharpETH.GeneralSender.TannerBits

