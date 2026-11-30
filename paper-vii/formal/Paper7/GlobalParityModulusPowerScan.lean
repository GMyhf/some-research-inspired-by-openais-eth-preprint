import Paper7.GlobalParityModulusPowerStep
import Paper7.GlobalParityPowerScan
import Paper7.GlobalParityPowerDot

/-! The actual chronological witness bits drive a polynomially bounded
ordinary family of the preceding fixed modular field operations. -/
namespace Paper7.GlobalParityModulusPowerScan
open GlobalParityModulusPowerStep GlobalParityModulusSamples GlobalParityModulusSelection
open NormalBarrier.BinaryModulus NormalBarrier.BinaryModulus.Physical NormalBarrier.QuotientRecovery.BinaryBasis
open QuadraticVerifier.RankReduction.Tape PermissionBareRecordRelation
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open scoped Classical BigOperators

def slot (start width j : Term k) := start.plus ((strideT width).times j)

theorem slot_index (start width j : Term k) (env : Fin k→ℕ) :
    (slot start width j).eval env=start.eval env+stride (width.eval env)*j.eval env := by
  change _+((strideT width).times j).eval env=_; rw [Term.times_value,stride_value]

def unitCode (width start : Term k) : Family k :=
  NativeGraphCounter.fill width start start (.pure_ (.eq index (.constant 0)))

def body (width mod_ z src start : Term k) : Family (k+1) :=
  step width.up mod_.up z.up (src.up.plus index) (slot start.up width.up index)

def scan (width mod_ z src start len : Term k) : Family k :=
  .seq (unitCode width start) (.each len (body width mod_ z src start))

def state (m z : Row (n+1)) (w : List Bool) : ℕ → Row (n+1)
  | 0 => oneWord n
  | j+1 => update m z (state m z w j) (w[j]?.getD false)

theorem state_value (v z : Row (n+1)) (w : List Bool) (j : ℕ) :
    decode v (state v z w j)=(decode v z)^GlobalParityFieldArithmetic.ordinal w j := by
  induction j with
  | zero => simp [state,GlobalParityFieldArithmetic.ordinal,decode,one_word]
  | succ j ih =>
    rw [state, GlobalParityModulusPowerStep.update_value, ih, GlobalParityFieldArithmetic.ordinal, two_mul, pow_add, pow_add]
    cases w[j]?.getD false <;> simp

theorem scanned (width mod_ z src start len : Term k) (env : Fin k→ℕ) (mem : ℤ→Bool) (v a : Row (n+1))
    (ws : List Bool) (W : width.eval env=n+1) (N : len.eval env=ws.length)
    (mf : mod_.eval env+(n+1)≤start.eval env) (zf : z.eval env+(n+1)≤start.eval env)
    (wf : src.eval env+ws.length≤start.eval env) (modWord : Encodes mem (mod_.eval env) v)
    (zWord : Encodes mem (z.eval env) a) (wb : ∀i:Fin ws.length,mem (src.eval env+i.val:ℕ)=ws[i.val]) :
    let out:=rows 0 mem ((scan width mod_ z src start len).rows env)
    agree (start.eval env) out mem ∧ Encodes out ((slot start width len).eval env) (state v a ws ws.length) := by
  let m0 := rows 0 mem ((unitCode width start).rows env)
  let F := body width mod_ z src start
  let loc := fun j => start.eval env+stride (n+1)*j
  let inv := fun j m => agree (start.eval env) m mem ∧ Encodes m (loc j) (state v a ws j)
  have first := unit_fill width (.constant 0) start env mem (0:Fin (n+1)) W rfl
  have init : inv 0 m0 := ⟨first.1,by simpa only [loc,Nat.mul_zero,Nat.add_zero,state,oneWord] using first.2⟩
  have next (j : ℕ) (jlen : j<len.eval env) (m : ℤ→Bool) (old : inv j m) : inv (j+1) (rows 0 m (F.rows (extend env j))) := by
    have hj : j<ws.length := N ▸ jlen
    let t:=extend env j
    let at_:=slot start.up width.up (index:Term (k+1))
    let flag:=src.up.plus (index:Term (k+1))
    have s : at_.eval t=loc j := by simp only [at_,t,slot_index,Term.lifted,index_value,W,loc]
    have f : flag.eval t=src.eval env+j := by change src.up.eval _+index.eval _=_; rw [Term.lifted,index_value]
    have l : start.eval env≤loc j := Nat.le_add_right ..
    have ww : width.up.eval t=n+1 := (Term.lifted ..).trans W
    have base := step_written width.up mod_.up z.up flag at_ t m v a (state v a ws j) ws[j] ww
      (by rw [Term.lifted,s];exact mf.trans l) (by rw [Term.lifted,s];exact zf.trans l)
      (by rw [f,s];omega) (by rw [Term.lifted];exact keepWord old.1 mf modWord)
      (by rw [Term.lifted];exact keepWord old.1 zf zWord)
      (by rw [f];exact (old.1 _ (by omega)).trans (wb ⟨j,hj⟩)) (s.symm ▸ old.2)
    rw [s] at base
    refine ⟨fun i hi=>(base.1 i (hi.trans_le l)).trans (old.1 i hi),?_⟩
    simpa only [loc,Nat.mul_succ,Nat.add_assoc,state,List.getElem?_eq_getElem hj,Option.getD_some] using base.2
  have done_ := NativeGraphCounter.folded F len env m0 inv init next
  simp only [scan,Family.rows,rows_append,slot_index,W,N]
  exact N ▸ done_

theorem dot_word (width mask word dest : Term k) (env : Fin k→ℕ) (m : ℤ→Bool) (a b : Row h)
    (W : width.eval env=h) (af : mask.eval env+h≤dest.eval env) (bf : word.eval env+h≤dest.eval env)
    (av : Encodes m (mask.eval env) a) (bv : Encodes m (word.eval env) b) :
    PermissionModulusTest.Correct (GlobalParityFieldArithmetic.dotP width mask word) env (dest.eval env) m
      (bit (form a (entry b))) := by
  let e := finCongr W
  let f := fun j:Fin h=>entry a j*entry b j
  change PermissionModulusTest.Correct _ _ _ _ (bit (∑ j, f j))
  rw [←e.sum_comp f]
  unfold GlobalParityFieldArithmetic.dotP
  apply GlobalParityFieldArithmetic.sum_; intro j
  rw [show f (e j)=entry a (e j)*entry b (e j) from rfl,bit_mul]
  apply PermissionModulusTest.pair
  · have val := av (e j)
    simpa only [PermissionModulusTest.Correct,GlobalParityFieldArithmetic.digits,PermissionModulusPredicate.Test.safe,
      PermissionModulusPredicate.Test.value,Term.plus,Term.eval,Bin.eval,Term.lifted,PermissionModulusTest.idx] using
      (And.intro (by have hi:=j.isLt;omega : mask.eval env+j.val<dest.eval env) val)
  · have val := bv (e j)
    simpa only [PermissionModulusTest.Correct,GlobalParityFieldArithmetic.digits,PermissionModulusPredicate.Test.safe,
      PermissionModulusPredicate.Test.value,Term.plus,Term.eval,Bin.eval,Term.lifted,PermissionModulusTest.idx] using
      (And.intro (by have hi:=j.isLt;omega : word.eval env+j.val<dest.eval env) val)

#print axioms scanned
#print axioms dot_word
end Paper7.GlobalParityModulusPowerScan
