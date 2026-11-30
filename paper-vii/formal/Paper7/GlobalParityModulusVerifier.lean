import Paper7.GlobalParityModulusPowerScan
import Paper7.GlobalParityOrdinaryFour

/-! A single ordinary verifier reads a modulus, point, mask, original input
and original witness. Its fixed public family computes the modular power,
its dual bit and the actual clocked answer of the original verifier. -/
namespace Paper7.GlobalParityModulusVerifier
open NormalBarrier.BinaryModulus NormalBarrier.BinaryModulus.Physical NormalBarrier.QuotientRecovery.BinaryBasis
open GlobalParityModulusSamples GlobalParityModulusSelection GlobalParityModulusPowerStep GlobalParityModulusPowerScan
open QuadraticVerifier.RankReduction.Tape PermissionModulusTest
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical

def W : Term 3 := .var 0
def P : Term 3 := .var 1
def N : Term 3 := .var 2
def mask : Term 3 := W.plus W
def input : Term 3 := mask.plus W
def witness : Term 3 := input.plus P
def start : Term 3 := witness.plus N
def lastWord : Term 3 := GlobalParityModulusPowerScan.slot start W N
def output : Term 3 := lastWord.plus W

def fieldCode : Family 3 := .seq (GlobalParityModulusPowerScan.scan W (.constant 0) W witness start N)
  ((GlobalParityFieldArithmetic.dotP W mask lastWord).program output)

def program (V : Verifier) : Family 3 := .seq fieldCode (.seq
  (ResidueInner.code V P N input witness (ResidueVerdict.next output)) (ResidueVerdict.combine output (·&&·)))

def env (n a : ℕ) : Fin 3→ℕ := ![n+1,a,n]

theorem addresses (n a : ℕ) :
    let e:=env n a
    W.eval e=n+1 ∧ P.eval e=a ∧ N.eval e=n ∧ mask.eval e=n+1+(n+1) ∧
    input.eval e=n+1+(n+1)+(n+1) ∧ witness.eval e=input.eval e+a ∧
    start.eval e=witness.eval e+n ∧ lastWord.eval e=start.eval e+stride (n+1)*n ∧
    output.eval e=lastWord.eval e+(n+1) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,slot_index ..,rfl⟩

theorem joined (V : Verifier) (x : Input) (n : ℕ) (v : Row (n+1)) (r : Raw (n+1)) (u : Fin n→Bool) (m : ℤ→Bool)
    (mv : Encodes m 0 v) (zv : Encodes m (n+1) (coeffRow r.1)) (bv : Encodes m ((n+1)+(n+1)) (coeffRow r.2))
    (xv : ResidueSlices.rawBits m (input.eval (env n x.1)) x.1=x.2)
    (uv : ResidueSlices.rawBits m (witness.eval (env n x.1)) n=u) :
    rows 0 m ((program V).rows (env n x.1)) (output.eval (env n x.1))=
      (bit (filterBit v r (List.ofFn u)) && Witness.verify V x u) := by
  let e := env n x.1; let ws := List.ofFn u
  obtain ⟨width,pp,nn,bp,ip,wp,sp,lp,op⟩ := addresses n x.1
  change W.eval e=_ at width; change P.eval e=_ at pp; change N.eval e=_ at nn
  change mask.eval e=_ at bp; change input.eval e=_ at ip
  change witness.eval e=input.eval e+x.1 at wp; change start.eval e=witness.eval e+n at sp
  change lastWord.eval e=start.eval e+stride (n+1)*n at lp; change output.eval e=lastWord.eval e+(n+1) at op
  have wl : ws.length=n := List.length_ofFn
  have actual (j : Fin ws.length) : m (witness.eval e+j.val:ℕ)=ws[j.val] := by
    let i : Fin n := ⟨j.val,wl ▸ j.isLt⟩
    exact (congrFun uv i).trans (List.getElem_ofFn ..).symm
  let scan_ := GlobalParityModulusPowerScan.scan W (.constant 0) W witness start N
  let m1 := rows 0 m (scan_.rows e)
  have sh := GlobalParityModulusPowerScan.scanned W (.constant 0) W witness start N e m v (coeffRow r.1) ws width
    (nn.trans wl.symm) (by change 0+(n+1)≤start.eval e;omega) (by omega) (by omega) mv (width.symm ▸ zv) actual
  have mh : Encodes m1 (mask.eval e) (coeffRow r.2) := keepWord sh.1 (by omega) (bp.symm ▸ bv)
  have power : Encodes m1 (lastWord.eval e) (state v (coeffRow r.1) ws ws.length) := sh.2
  have dot := dot_word W mask lastWord output e m1 (coeffRow r.2) _ width (by omega) (by omega) mh power
  let dp := GlobalParityFieldArithmetic.dotP W mask lastWord
  let m2 := rows 0 m1 ((dp.program output).rows e)
  have bitOut := dp.exec output e m1 (output.eval e) le_rfl dot.1 m1 (fun _ _=>rfl)
  have semantic : form (coeffRow r.2) (entry (state v (coeffRow r.1) ws ws.length))=filterBit v r ws := by
    have ord : GlobalParityFieldArithmetic.ordinal ws ws.length=GlobalParityTowerPower.exponent ws.reverse := by
      simpa using GlobalParityFieldArithmetic.ordinal_source ws ws.length le_rfl
    rw [filter_exact,←ord]
    rw [← state_value,← chart_word]
    simp [functional]
  have result : m2 (output.eval e)=bit (filterBit v r ws) := (bitOut.1.trans dot.2).trans (congrArg bit semantic)
  have keep : agree (start.eval e) m2 m := fun i hi => (bitOut.2 i (by omega)).trans (sh.1 i hi)
  let native_:=ResidueInner.code V P N input witness (ResidueVerdict.next output)
  let m3:=rows 0 m2 (native_.rows e)
  have original := ResidueInner.original V P N input witness (ResidueVerdict.next output) e m (start.eval e)
    (by omega) (by omega) (by change start.eval e≤output.eval e+1;omega) m2 keep
  have decided : ResidueInner.answer V m (P.eval e) (N.eval e) (input.eval e) (witness.eval e)=Witness.verify V x u := by
    change (run V.decider.machine (V.decider.initial (pair ⟨x.1,ResidueSlices.rawBits m (input.eval (env n x.1)) x.1⟩ (ResidueSlices.rawBits m (witness.eval (env n x.1)) n))) (V.time ⟨x.1,ResidueSlices.rawBits m (input.eval (env n x.1)) x.1⟩ n)).register V.decider.accept=_
    rw [xv,uv];rfl
  have both := (ResidueVerdict.singleton output (ResidueVerdict.next output) output (·&&·) e m3).1
  simp only [program,fieldCode,ResidueVerdict.combine,Family.rows,rows_append]
  exact both.trans (congrArg₂ (·&&·) ((original.2 _ (Nat.lt_succ_self _)).trans result) (original.1.trans decided))

#print axioms joined
end Paper7.GlobalParityModulusVerifier
