import Paper7.NativeFrequencyFlags
import Paper7.PermissionBarePrefixMachine
import Paper7.NativeBinaryZeroExtend
import Paper7.NativeOneHotCompareLoop
import Paper7.NativeFamilyCompose

/-! One fixed family computes the frequency of an actual choice
code and compares it with the actual original exponent field. -/
namespace Paper7.NativeFrequency
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionExposedCompactRank PermissionExposedShiftMachine

theorem count_le (bits:ℕ→Bool) (n:ℕ):rank bits n≤n:=by
  induction n with
  | zero=>exact le_rfl
  | succ n ih=>
    rw [PermissionExposedCompactRank.step]
    cases bits n <;> simp_all
    omega

def gridT:Term 7:=PermissionBarePrefixMachine.gridA (.var 6) (.var 2)
def wideT:Term 7:=(Term.var 2).plus (.constant 1)
def paddedT:Term 7:=gridT.plus (wideT.times wideT)
def widthT:Term 7:=(Term.var 4).plus (.var 2)
def accT:Term 7:=paddedT.plus (widthT.plus (.constant 1))
def lastT:Term 7:=gridT.plus ((Term.var 2).times wideT)
def flagArgs:Fin 6→Term 7:=![.var 0,.var 1,.var 2,.var 3,.var 6,accT]
def comparisonArgs:Fin 6→Term 7:=![widthT,.var 2,paddedT,lastT,accT,accT]
def paintFlags:Family 7:=Family.Window.place flagsFamily flagArgs (.constant 0)
def compare:Family 7:=Family.Window.place NativeOneHotCompare.family comparisonArgs (.constant 0)
def machine:Family 7:=.seq paintFlags
  (.seq (PermissionBarePrefixMachine.grid (.var 6) (.var 2))
    (.seq (NativeBinaryZeroExtend.code (.var 4) wideT (.var 5) paddedT)
      (.seq (gateTemplate (.constant 0) (.constant 0) accT (fun _ _=>false)) compare)))

theorem flags_rows (v:Fin 7→ℕ):paintFlags.rows v=flagsFamily.rows ![v 0,v 1,v 2,v 3,v 6,accT.eval v]:=by
  rw [paintFlags,NativeFamilyCompose.zero_rows]
  congr 1
  funext i;fin_cases i <;> rfl

theorem compare_rows (v:Fin 7→ℕ):compare.rows v=NativeOneHotCompare.family.rows
    ![widthT.eval v,v 2,paddedT.eval v,lastT.eval v,accT.eval v,accT.eval v]:=by
  rw [compare,NativeFamilyCompose.zero_rows]
  congr 1
  funext i;fin_cases i <;> rfl

#print axioms count_le
#print axioms flags_rows
#print axioms compare_rows
end Paper7.NativeFrequency
