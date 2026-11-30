import Paper7.GlobalParityPhysicalEuclidRounds
import Paper7.GlobalParityModulusSelection

/-! A bounded modular Frobenius ladder and the actual two input coefficient
windows for the binary gcd. Every candidate supplies its own low modulus bits. -/
namespace Paper7.GlobalParityPhysicalFrobenius
open Polynomial GlobalParityModularFrobenius GlobalParityModulusSelection GlobalParityPhysicalEuclid GlobalParityModulusPowerStep
open NormalBarrier.BinaryModulus NormalBarrier.BinaryModulus.Physical NormalBarrier.QuotientRecovery NormalBarrier.QuotientRecovery.BinaryBasis
open QuadraticVerifier.RankReduction.Tape PermissionBareRecordRelation PermissionBarePhysicalField
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open scoped Classical

theorem xword_at (v : Row (n+1)) (pos : 1<n+1) : xWord v=packed (unit (⟨1,pos⟩ : Fin (n+1))) := by
  have poly : polyWord (packed (unit (⟨1,pos⟩ : Fin (n+1))))=Polynomial.X := by
    ext i
    by_cases h : i<n+1
    · rw [polyWord,fromFn_coeff_low _ h,entry_packed,coeff_X]; simp [unit,eq_comm]
    · rw [polyWord,fromFn_coeff_high _ (by omega),coeff_X,if_neg (by omega)]
  have decoded : decode v (xWord v)=decode v (packed (unit (⟨1,pos⟩ : Fin (n+1)))) := by rw [x_value,decode,poly]
  have same := (chart v).injective ((chart_word v _).trans (decoded.trans (chart_word v _).symm))
  apply Vector.ext; intro i hi; exact congrFun same ⟨i,hi⟩

def location (w base j : Term k) := base.plus ((resultAddress w w).times j)

theorem location_value (w a j : Term k) (v : Fin k→ℕ) :
    (location w a j).eval v=a.eval v+(w.eval v+totalMul (w.eval v))*j.eval v := by
  change _+((resultAddress w w).times j).eval v=_;rw [Term.times_value,product_location]

def body (w mod_ base : Term k) : Family (k+1) :=
  let r:=location w.up base.up index
  clean w.up mod_.up r r (r.plus w.up)

def ladder (w mod_ base len : Term k) := Family.each len (body w mod_ base)

theorem ladder_written (w mod_ base len : Term k) (env : Fin k→ℕ) (mem : ℤ→Bool) (v : Row (n+1))
    (W : w.eval env=n+1) (fit : mod_.eval env+(n+1)≤base.eval env) (md : Encodes mem (mod_.eval env) v)
    (x : Encodes mem (base.eval env) (xWord v)) :
    let out:=rows 0 mem ((ladder w mod_ base len).rows env)
    agree (base.eval env+(n+1)) out mem ∧ Encodes out ((location w base len).eval env) (squares v (len.eval env)) := by
  let loc:=fun j=>base.eval env+(n+1+totalMul (n+1))*j
  let inv:=fun j m=>agree (base.eval env+(n+1)) m mem ∧ Encodes m (loc j) (squares v j)
  have init : inv 0 mem := ⟨fun _ _=>rfl,by simpa only [loc,Nat.mul_zero,Nat.add_zero,squares] using x⟩
  have next (j : ℕ) (_ : j<len.eval env) (m : ℤ→Bool) (h : inv j m) : inv (j+1) (rows 0 m ((body w mod_ base).rows (extend env j))) := by
    let t:=extend env j;let r:=location w.up base.up (index:Term (k+1))
    have loc_ : r.eval t=loc j := by simp only [r,t,location_value,Term.lifted,index_value,W,loc]
    have wt : w.up.eval t=n+1 := (Term.lifted ..).trans W
    have at_ : (r.plus w.up).eval t=loc j+(n+1) := by change r.eval t+w.up.eval t=_;rw [loc_,wt]
    have lower : base.eval env≤loc j := Nat.le_add_right ..
    have clean_ := clean_product w.up mod_.up r r (r.plus w.up) t m v (squares v j) (squares v j) wt
      (by rw [Term.lifted,loc_,at_];omega) (by rw [Term.lifted];exact keepWord h.1 (by omega) md)
      (loc_.symm ▸ h.2) (loc_.symm ▸ h.2)
    have end_ : (resultAddress w.up (r.plus w.up)).eval t=loc (j+1) := by
      rw [product_location,wt,at_]; simp only [loc,Nat.mul_succ,Nat.add_assoc]
    rw [at_,end_] at clean_
    exact ⟨fun i hi=>(clean_.1 i (by omega)).trans (h.1 i hi),clean_.2⟩
  rw [location_value,W]; exact NativeGraphCounter.folded (body w mod_ base) len env mem inv init next

def topRel (w a j : Term k) : Rel k :=
  .or (.pure_ (.eq j w)) (.and (.pure_ (less j w)) (digit a j))

def sumRel (w a b j : Term k) : Rel k :=
  .and (.pure_ (less j w)) (Physical.parity (digit a j) (digit b j))

def pairInit (w mod_ x sq dest : Term k) : Family k :=
  let h:=w.plus (.constant 1)
  .seq (NativeGraphCounter.fill h dest dest (topRel w.up mod_.up index))
    (NativeGraphCounter.fill h (dest.plus h) (dest.plus h) (sumRel w.up sq.up x.up index))

theorem top_digit (r : Row h) (b : ZMod 2) (i : Fin (h+1)) :
    entry (appendTop r b) i = if low:i.val<h then entry r ⟨i.val,low⟩ else b := by
  refine Fin.lastCases ?_ (fun q=>?_) i
  · simp [appendTop,entry_packed]
  · simp [appendTop,entry_packed,q.isLt]

theorem pair_initialized (w mod_ x sq dest : Term d) (env : Fin d→ℕ) (m : ℤ→Bool) (v : Row (n+1)) (j : ℕ)
    (W : w.eval env=n+1) (mf : mod_.eval env+(n+1)≤dest.eval env) (xf : x.eval env+(n+1)≤dest.eval env)
    (sf : sq.eval env+(n+1)≤dest.eval env) (md : Encodes m (mod_.eval env) v)
    (xv : Encodes m (x.eval env) (xWord v)) (sv : Encodes m (sq.eval env) (squares v j)) :
    let out:=rows 0 m ((pairInit w mod_ x sq dest).rows env)
    agree (dest.eval env) out m ∧ Encodes out (dest.eval env) (appendTop v 1) ∧
      Encodes out (dest.eval env+(n+1+1)) (appendTop (difference v j) 0) := by
  let h:=w.plus (.constant 1);let d2:=dest.plus h
  let m1:=rows 0 m ((NativeGraphCounter.fill h dest dest (topRel w.up mod_.up index)).rows env)
  have hval : h.eval env=n+1+1 := by change w.eval env+1=_;rw [W]
  have dval : d2.eval env=dest.eval env+(n+1+1) := congrArg (dest.eval env+·) hval
  have first:=NativeGraphCounter.filled h dest dest (topRel w.up mod_.up index) env m le_rfl
  have left : Encodes m1 (dest.eval env) (appendTop v 1) := by
    intro i;apply (first.2 i.val (by rw [hval];exact i.isLt)).trans
    apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq,top_digit]
    simp only [topRel,Rel.holds,Test.holds,less_,Term.lifted,W,index_value]
    by_cases lo : i.val<n+1
    · simp only [lo.ne,lo,false_or,true_and,dif_pos,bit,decide_eq_true_eq]
      exact digit_truth mod_.up index _ _ _ ⟨i.val,lo⟩ _ (index_value ..) (by rw [Term.lifted];exact mf) (by rw [Term.lifted];exact md)
    · have eq : i.val=n+1 := by have := i.isLt;omega
      simp [eq,bit]
  have second:=NativeGraphCounter.filled h d2 d2 (sumRel w.up sq.up x.up index) env m1 le_rfl
  have sx : Encodes m1 (sq.eval env) (squares v j) := keepWord first.1 sf sv
  have xx : Encodes m1 (x.eval env) (xWord v) := keepWord first.1 xf xv
  have right : Encodes (rows 0 m1 ((NativeGraphCounter.fill h d2 d2 (sumRel w.up sq.up x.up index)).rows env)) (d2.eval env) (appendTop (difference v j) 0) := by
    intro i;apply (second.2 i.val (by rw [hval];exact i.isLt)).trans
    rw [top_digit]
    by_cases lo : i.val<n+1
    · let ix : Fin (n+1):=⟨i.val,lo⟩
      rw [dif_pos lo,difference,entry_add,bit_add]
      have castDigit (a : Term d) (r : Row (n+1)) (fit : a.eval env+(n+1)≤dest.eval env) (enc : Encodes m1 (a.eval env) r) :
          decide ((digit a.up index).holds (extend env i.val) m1 (d2.eval env))=bit (entry r ix) := by
        apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,bit,decide_eq_true_eq]
        exact digit_truth a.up index _ _ _ ix _ (index_value ..) (by rw [Term.lifted];omega) (by rw [Term.lifted];exact enc)
      simp only [sumRel,Rel.holds,less_,Term.lifted,index_value,W,lo,true_and]
      rw [parity_truth,castDigit sq _ sf sx,castDigit x _ xf xx]
    · apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,dif_neg lo]
      change ((less index w.up).holds (extend env i.val) ∧ _) ↔ _
      simp [less_,Term.lifted,index_value,W,lo,bit]
  simp only [pairInit,Family.rows,rows_append]; rw [←dval]
  exact ⟨fun i hi=>(second.1 i (by omega)).trans (first.1 i hi),keepWord second.1 (by omega) left,right⟩

#print axioms ladder_written
#print axioms pair_initialized
end Paper7.GlobalParityPhysicalFrobenius
