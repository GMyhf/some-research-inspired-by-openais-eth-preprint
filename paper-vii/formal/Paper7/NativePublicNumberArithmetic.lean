import Paper7.NativePublicNumberFiles

namespace Paper7.NativePublicNumbers
open NativeDfsControl.Files
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

theorem binary {α:Type} (src:α→Word) (a b:α→ℕ)
    (left:Prints src (fun q=>tally (a q))) (right:Prints src (fun q=>tally (b q)))
    (t:Term 2):Prints src (fun q=>tally (t.eval (![a q,b q]))):=by
  apply term src (by decide:2≤252) (fun q=>![a q,b q]) _ t
  intro j
  fin_cases j
  · exact left
  · exact right

theorem add {α:Type} (src:α→Word) (a b:α→ℕ)
    (left:Prints src (fun q=>tally (a q))) (right:Prints src (fun q=>tally (b q))):
    Prints src (fun q=>tally (a q+b q)):=
  binary src a b left right ((Term.var 0).plus (.var 1))

theorem sub {α:Type} (src:α→Word) (a b:α→ℕ)
    (left:Prints src (fun q=>tally (a q))) (right:Prints src (fun q=>tally (b q))):
    Prints src (fun q=>tally (a q-b q)):=
  binary src a b left right ((Term.var 0).minus (.var 1))

theorem mul {α:Type} (src:α→Word) (a b:α→ℕ)
    (left:Prints src (fun q=>tally (a q))) (right:Prints src (fun q=>tally (b q))):
    Prints src (fun q=>tally (a q*b q)):=by
  have value:=binary src a b left right ((Term.var 0).times (.var 1))
  apply value.congr
  intro q
  apply congrArg tally
  rw [Term.times_value]
  rfl

theorem scale {α:Type} (src:α→Word) (n:ℕ) (a:α→ℕ)
    (printed:Prints src (fun q=>tally (a q))):Prints src (fun q=>tally (n*a q)):=
  mul src (fun _=>n) a (constant src (tally n)) printed

end Paper7.NativePublicNumbers
#print axioms Paper7.NativePublicNumbers.mul
