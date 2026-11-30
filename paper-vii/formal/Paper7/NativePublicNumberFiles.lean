import Paper7.NativePublicLogField
import Paper7.NativeDfsRawFiles
import Paper7.NativeGraphPacketSymbols

/-! Ordinary unary files for measured logarithms, integer quotients
and bounded public powers. The programs generate their own grid and
write every output bit; their costs are in the real supplied file. -/
noncomputable section
namespace Paper7.NativePublicNumbers
open NativeDfsControl NativeDfsControl.Files NativeBinary
open NativePhysicalSlots.File NativePhysicalSlots.Stream
open PermissionBarePhysicalField PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Public
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem measured {α:Type} (hk:k≤252) (ns:α→Fin k→ℕ) (F:Family k) (g:Field k)
    (cap:Term k) (value:α→ℕ)
    (correct:∀q,Exact g (ns q) (rows 0 (memory []) (F.rows (ns q))) (cap.eval (ns q)) (value q)):
    Prints (fun q=>rawSource hk (ns q) []) (fun q=>tally (value q)):=by
  let plan:Plan k:=select_ g.test (many index true)
  obtain ⟨D,o,f,A,e,clock,written⟩:=physical hk F plan g.limit cap
  apply Prints.raw (q:=fun q=>RawFamily.binarySource hk (ns q) []) (copy _) clock
  intro q
  have exact_:=correct q
  have out:=written (ns q) [] ((Nat.zero_le _).trans_lt exact_.1)
  apply out.trans
  apply (selected_ g.test (many index true) (g.limit.eval (ns q))
    (rows 0 (memory []) (F.rows (ns q))) (cap.eval (ns q)) (value q) (ns q)
    exact_.1 (fun j _=>exact_.2 j)).trans
  rw [many_ index true _ _ _ _ (by rw [index_value];exact exact_.1.le),index_value]
  rfl

def logRoom:Term 1:=((Term.constant 2).times (.var 0)).plus (.constant 1)

theorem logarithm {α:Type} (n:α→ℕ) (positive:∀q,0<n q):
    Prints (fun q=>rawSource (by decide:1≤252) (![n q]) []) (fun q=>tally (Nat.clog 2 (n q))):=by
  let F:=PermissionExposedPublicPowers.family (.constant 0) logRoom
  let C:=PermissionExposedPublicPowers.top (.constant 0) logRoom
  apply measured (by decide:1≤252) (fun q=>![n q]) F
    (NativePublicLog.field (.constant 0) logRoom (.var 0)) C (fun q=>Nat.clog 2 (n q))
  intro q
  apply NativePublicLog.measured
  · exact (power_grid (.constant 0) logRoom (![n q]) (memory [])).1
  · exact positive q
  · simp only [logRoom,Term.plus,Term.eval,Bin.eval,Term.times_value,Matrix.cons_val_zero]
    omega

theorem quotient {α:Type} (a b:α→ℕ) (positive:∀q,0<b q):
    Prints (fun q=>rawSource (by decide:2≤252) (![a q,b q]) []) (fun q=>tally (a q/b q)):=by
  apply measured (by decide:2≤252) (fun q=>![a q,b q]) .empty
    ((input (Term.var 0)).quot (input (.var 1))) (.constant 0) (fun q=>a q/b q)
  intro q
  exact (entered (Term.var 0) (![a q,b q]) _ 0).div
    (entered (Term.var 1) (![a q,b q]) _ 0) (positive q)

theorem power {α:Type} (n B:α→ℕ) (fits:∀q,2^n q≤B q):
    Prints (fun q=>rawSource (by decide:2≤252) (![n q,B q]) []) (fun q=>tally (2^n q)):=by
  let F:=PermissionExposedPublicPowers.family (.constant (k:=2) 0) (.var 1)
  let C:=PermissionExposedPublicPowers.top (.constant (k:=2) 0) (.var 1)
  apply measured (by decide:2≤252) (fun q=>![n q,B q]) F
    (NativeGraphTable.powerField (.constant 0) (.var 1) (.var 0)) C (fun q=>2^n q)
  intro q
  exact NativeGraphTable.power_read (.constant 0) (.var 1) (.var 0) (![n q,B q]) _ _
    (power_grid (.constant (k:=2) 0) (.var 1) (![n q,B q]) (memory [])).1
    ((Nat.lt_two_pow_self (n:=n q)).le.trans (fits q)) (fits q)

theorem logarithm_from {α:Type} (src:α→Word) (n:α→ℕ) (positive:∀q,0<n q)
    (printed:Prints src (fun q=>tally (n q))):
    Prints src (fun q=>tally (Nat.clog 2 (n q))):=by
  have fields (j:Fin 1):Prints src (fun q=>tally ((![n q]:Fin 1→ℕ) j)):=by
    fin_cases j
    exact printed
  exact (frame src (by decide:1≤252) (fun q=>![n q]) (fun _=>[]) fields (constant src [])).then_
    (logarithm n positive)

theorem quotient_from {α:Type} (src:α→Word) (a b:α→ℕ) (positive:∀q,0<b q)
    (left:Prints src (fun q=>tally (a q))) (right:Prints src (fun q=>tally (b q))):
    Prints src (fun q=>tally (a q/b q)):=by
  have fields (j:Fin 2):Prints src (fun q=>tally ((![a q,b q]:Fin 2→ℕ) j)):=by
    fin_cases j
    · exact left
    · exact right
  exact (frame src (by decide:2≤252) (fun q=>![a q,b q]) (fun _=>[]) fields (constant src [])).then_
    (quotient a b positive)

theorem power_from {α:Type} (src:α→Word) (n B:α→ℕ) (fits:∀q,2^n q≤B q)
    (exponent:Prints src (fun q=>tally (n q))) (bound:Prints src (fun q=>tally (B q))):
    Prints src (fun q=>tally (2^n q)):=by
  have fields (j:Fin 2):Prints src (fun q=>tally ((![n q,B q]:Fin 2→ℕ) j)):=by
    fin_cases j
    · exact exponent
    · exact bound
  exact (frame src (by decide:2≤252) (fun q=>![n q,B q]) (fun _=>[]) fields (constant src [])).then_
    (power n B fits)

end Paper7.NativePublicNumbers
#print axioms Paper7.NativePublicNumbers.logarithm_from
#print axioms Paper7.NativePublicNumbers.quotient_from
#print axioms Paper7.NativePublicNumbers.power_from
