import Paper7.NativePublicNumberFiles

/-! Materialize a bounded public integer in the original compact
big-endian format. The machine builds its own power grid from the
two actual unary arguments. -/
noncomputable section
namespace Paper7.NativePublicNumbers
open NativeDfsControl.Files NativeBinary NativePhysicalSlots.File NativePhysicalSlots.Stream
open PermissionBarePhysicalField PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def binaryRoom:Term 2:=((Term.var 0).plus (.var 1)).plus (.constant 1)

theorem binary_file {α:Type} (w n:α→ℕ) (fits:∀q,n q<2^w q):
    Prints (fun q=>rawSource (by decide:2≤252) (![w q,n q]) [])
      (fun q=>CircuitEncoding.Code.field (w q) (n q)):=by
  let F:=PermissionExposedPublicPowers.family (.constant 0) binaryRoom
  let C:=PermissionExposedPublicPowers.top (.constant 0) binaryRoom
  obtain ⟨D,o,f,A,e,clock,written⟩:=physical (by decide:2≤252) F
    (word (.constant 0) binaryRoom (.var 0) (.var 1)) binaryRoom C
  apply Prints.raw (q:=fun q=>RawFamily.binarySource (by decide:2≤252) (![w q,n q]) []) (copy _) clock
  intro q
  have pos:0<binaryRoom.eval (![w q,n q]):=Nat.zero_lt_succ _
  have out:=written (![w q,n q]) [] pos
  apply out.trans
  apply word_
  · exact (power_grid (.constant (k:=2) 0) binaryRoom (![w q,n q]) (memory [])).1
  · change w q≤w q+n q+1
    omega
  · change w q≤w q+n q+1
    omega
  · change n q≤w q+n q+1
    omega
  · exact fits q

theorem binary_from {α:Type} (src:α→Word) (w n:α→ℕ) (fits:∀q,n q<2^w q)
    (width:Prints src (fun q=>tally (w q))) (number:Prints src (fun q=>tally (n q))):
    Prints src (fun q=>CircuitEncoding.Code.field (w q) (n q)):=by
  have fields (j:Fin 2):Prints src (fun q=>tally ((![w q,n q]:Fin 2→ℕ) j)):=by
    fin_cases j
    · exact width
    · exact number
  exact (frame src (by decide:2≤252) (fun q=>![w q,n q]) (fun _=>[]) fields (constant src [])).then_
    (binary_file w n fits)

end Paper7.NativePublicNumbers
#print axioms Paper7.NativePublicNumbers.binary_from
