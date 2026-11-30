import ClauseTannerBits

namespace SharpETH.GeneralSender.TannerBits
open Paper7 NativeDfsControl.Files
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter

private theorem arith {α : Type} (raw : α→Word) (x y : α→Nat)
    (X : Prints raw (fun q=>tally (x q))) (Y : Prints raw (fun q=>tally (y q)))
    (p : Term 2) : Prints raw (fun q=>tally (p.eval (![x q,y q]))) := by
  apply term raw (by decide : 2≤252) (fun q=>![x q,y q]) _ p
  intro j
  fin_cases j
  · exact X
  · exact Y

def WalshRead := Nat × Word
def walshInput (p : WalshRead) : Word := pair (tally p.1) p.2
def walshGap (p : WalshRead) : Nat :=
  (p.2.length - 2*ones p.2) + (2*ones p.2 - p.2.length)

theorem integer_gap (p : WalshRead) :
    walshGap p = ((p.2.length : Int)-2*(ones p.2 : Int)).natAbs := by
  unfold walshGap
  omega

/-- Exact q|D-2W| ≤ D test from physically read bits (one parity bit
per shift/port). Multiplicative counts are small, not candidate ranks. -/
theorem actual_walsh_threshold :
    Prints walshInput (fun p=>[decide (p.1*walshGap p≤p.2.length)]) := by
  let r := copy walshInput
  have D : Prints walshInput (fun p=>tally p.2.length) := by
    apply (r.second.then_ (substitute Prod.snd (fun _=>[true]))).congr
    intro p
    rw [←List.map_eq_flatMap,List.map_const']
    rfl
  have W : Prints walshInput (fun p=>tally (ones p.2)) := r.second.then_ (tally_ones.reindex Prod.snd)
  have twice : Prints walshInput (fun p=>tally (2*ones p.2)) := by
    apply (W.append W).congr
    intro p
    simp [Nat.two_mul,tally]
  have hterm : Prints walshInput (fun p=>tally (walshGap p)) := by
    let f : Term 2 := ((Term.var 0 : Term 2).minus (.var 1)).plus ((Term.var 1 : Term 2).minus (.var 0))
    exact arith walshInput _ _ D twice f
  have product : Prints walshInput (fun p=>tally (p.1*walshGap p)) := by
    apply (arith walshInput _ _ (r.first) hterm ((Term.var 0 : Term 2).times (.var 1))).congr
    intro p
    rw [Term.times_value]
    rfl
  have failed : Prints walshInput (fun p=>tally (p.1*walshGap p-p.2.length)) :=
    arith walshInput _ _ product D ((Term.var 0 : Term 2).minus (.var 1))
  apply (failed.ifEmpty (constant _ [true]) (constant _ [false])).congr
  intro p
  change (if (tally (p.1*walshGap p-p.2.length)).length=0 then [true] else [false]) = _
  by_cases h : p.1*walshGap p≤p.2.length <;>
    simp [tally,Nat.sub_eq_zero_iff_le,h]

#print axioms integer_gap
#print axioms actual_walsh_threshold
end SharpETH.GeneralSender.TannerBits



