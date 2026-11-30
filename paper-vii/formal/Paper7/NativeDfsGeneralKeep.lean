import Paper7.NativeDfsPointMenu
import Paper7.NativePhysicalStreamFile
import Paper7.NativeFamilyGuardTemplate

/-! The original dyadic retention test reads its real mesh ordinal
and generates 2^u internally from the original u and packet length. -/
noncomputable section
namespace Paper7.NativeGeneralKeep
open NativeBinary NativePhysicalSlots.File NativePhysicalSlots.Stream NativeDfsSchedule.Point
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation Interpreter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def dims (a u j:ℕ):Fin 3→ℕ:=![2^a,u,j]
def allowance:Term 3:=(NativeFamilyGuard.parameters 3).plus (.constant 2)
def grid:Family 3:=PermissionExposedPublicPowers.family (.constant 0) allowance
def cap:Term 3:=PermissionExposedPublicPowers.top (.constant 0) allowance
def keep_:Rel 3:=.ex (allowance.plus (.constant 1))
  (.and (powerAt (.constant 0) allowance.up (Term.var (k:=3) 1).up index)
    (.not (.pure_ (sameLow (Term.var (k:=3) 2).up (Term.var (k:=3) 0).up index))))

theorem scanned (a u j:ℕ) (small:u≤a) (m:ℤ→Bool) (C:ℕ)
    (powers:Powers m 0 (allowance.eval (dims a u j)) C):
    keep_.holds (dims a u j) m C↔j%2^u≠2^a%2^u:=by
  let v:=dims a u j
  let U:=allowance.eval v
  have bound:2^u≤U:=by
    have b:=NativeFamilyGuard.parameters_bound v 0
    have p:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) small
    change (2:ℕ)^u≤(NativeFamilyGuard.parameters 3).eval v+2
    change 2^a≤(NativeFamilyGuard.parameters 3).eval v at b
    omega
  have degree_:u≤U:=(Nat.lt_two_pow_self (n:=u)).le.trans bound
  have power_ (q:ℕ) (hq:q<U+1):
      (powerAt (.constant 0) allowance.up (Term.var (k:=3) 1).up index).holds (extend v q) m C↔q=2^u:=by
    have g:Powers m ((Term.constant (k:=4) 0).eval (extend v q)) (allowance.up.eval (extend v q)) C:=by
      simpa only [Term.eval,Term.lifted] using powers
    simpa only [Term.lifted,index_value] using
      read_power (.constant (k:=4) 0) allowance.up (Term.var (k:=3) 1).up index (extend v q) m C g
        (by simpa only [Term.lifted] using degree_) (by rw [index_value,Term.lifted];omega)
  have residue:
      (sameLow (Term.var (k:=3) 2).up (Term.var (k:=3) 0).up index).holds (extend v (2^u))↔j%2^u=2^a%2^u:=by
    simpa only [Term.lifted,index_value] using
      same_low (Term.var (k:=3) 2).up (Term.var (k:=3) 0).up index (extend v (2^u))
        (by rw [index_value];exact Nat.two_pow_pos u)
  change (∃q<U+1,_ ∧ ¬_)↔_
  constructor
  · rintro ⟨q,hq,power,neq⟩
    obtain rfl: q=2^u:=(power_ q hq).mp power
    exact fun same=>neq (residue.mpr same)
  · intro no
    exact ⟨2^u,Nat.lt_succ_of_le bound,(power_ _ (Nat.lt_succ_of_le bound)).mpr rfl,fun yes=>no (residue.mp yes)⟩

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃F:Input→Input,∃A e:ℕ,
    PrintsWithin D o F (fun n=>A*(n+1)^e) ∧
    ∀a u j,u≤a→Fields.bits (F (RawFamily.binarySource (by decide:3≤252) (dims a u j) []))=
      [decide (j%2^u≠2^a%2^u)]:=by
  obtain ⟨D,o,F,A,e,clock,printed⟩:=physical (by decide:3≤252) grid (put keep_) (.constant 1) cap
  refine ⟨D,o,F,A,e,clock,?_⟩
  intro a u j small
  rw [printed _ _ (by change 0<1;decide),one_]
  congr 1
  apply decide_eq_decide.mpr
  exact scanned a u j small _ _ (power_grid (.constant 0) allowance (dims a u j) (memory [])).1

end Paper7.NativeGeneralKeep
#print axioms Paper7.NativeGeneralKeep.ordinary
