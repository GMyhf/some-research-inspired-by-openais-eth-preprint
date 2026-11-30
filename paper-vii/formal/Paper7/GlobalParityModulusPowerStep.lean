import Paper7.NormalBarrierTracePhysicalCleanProduct
import Paper7.GlobalParityModulusSamples

/-! Physical square-and-multiply for a binary quotient given on the input.
Both product workspaces are initialized by the program itself. -/
namespace Paper7.GlobalParityModulusPowerStep
open NormalBarrier.BinaryModulus NormalBarrier.BinaryModulus.Physical
open NormalBarrier.QuotientRecovery NormalBarrier.QuotientRecovery.BinaryBasis
open QuadraticVerifier.RankReduction.Tape PermissionBareRecordRelation
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open scoped Classical

theorem keepWord {k : ℕ} {new old : ℤ→Bool} {H a : ℕ} {r : Row k}
    (agrees : agree H new old) (fit : a+k≤H) (word : Encodes old a r) : Encodes new a r :=
  fun i => (agrees _ (by have h:=i.isLt; omega)).trans (word i)

def pickFactor (z flag j : Term d) : Rel d :=
  .or (.and (.read flag) (.read (z.plus j))) (.and (.not (.read flag)) (.pure_ (.eq j (.constant 0))))

def factorCode (w z flag dest : Term d) : Family d :=
  NativeGraphCounter.fill w dest dest (pickFactor z.up flag.up index)

theorem factor_written (w z flag dest : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (a : Row (n+1)) (b : Bool)
    (width : w.eval v=n+1) (fit : z.eval v+(n+1)≤dest.eval v) (loc : flag.eval v<dest.eval v)
    (word : Encodes m (z.eval v) a) (fb : m (flag.eval v)=b) :
    let out:=rows 0 m ((factorCode w z flag dest).rows v)
    agree (dest.eval v) out m ∧ Encodes out (dest.eval v) (if b then a else oneWord n) := by
  have write_ := NativeGraphCounter.filled w dest dest (pickFactor z.up flag.up index) v m le_rfl
  refine ⟨write_.1,?_⟩; intro i
  apply (write_.2 i.val (by rw [width]; exact i.isLt)).trans
  apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]
  have hi := i.isLt
  have pos : (z.up.plus index).eval (extend v i.val)=z.eval v+i.val := by change z.up.eval _+index.eval _=_; rw [Term.lifted,index_value]
  simp only [pickFactor,Rel.holds,Test.holds,pos,Term.lifted,index_value,Term.eval,loc,
    show z.eval v+i.val<dest.eval v by omega,fb,word i,true_and]
  cases b with
  | true => simp
  | false =>
    by_cases eq : i=0
    · subst i; simp [oneWord,entry_packed,unit,bit]
    · have ne : i.val≠0 := fun h => eq (Fin.ext h)
      simp [ne,Ne.symm eq,oneWord,entry_packed,unit,bit]

def totalMul (w : ℕ) := 1+(w+w)*w
def stride (w : ℕ) := 3*w+2*totalMul w

def strideT (w : Term k) : Term k :=
  ((Term.constant 3).times w).plus ((Term.constant 2).times ((Term.constant 1).plus ((w.plus w).times w)))

theorem stride_value (w : Term k) (v : Fin k→ℕ) : (strideT w).eval v=stride (w.eval v) := by
  simp only [strideT,stride,totalMul,Term.times_value,Term.plus,Term.eval,Bin.eval]

theorem product_location (w s : Term k) (v : Fin k→ℕ) :
    (resultAddress w s).eval v = s.eval v+totalMul (w.eval v) := by
  change _+(1+((w.plus w).times w).eval v)=_; rw [Term.times_value]; rfl

def step (w mod_ z flag acc : Term k) : Family k :=
  let sqStart := acc.plus w
  let square := resultAddress w sqStart
  let factor := square.plus w
  let mulStart := factor.plus w
  .seq (clean w mod_ acc acc sqStart) (.seq (factorCode w z flag factor) (clean w mod_ square factor mulStart))

def update (v z x : Row (n+1)) (b : Bool) : Row (n+1) :=
  (multiply v (multiply v x x).1 (if b then z else oneWord n)).1

theorem update_value (v z x : Row (n+1)) (b : Bool) :
    decode v (update v z x b)=decode v x*decode v x*(if b then decode v z else 1) := by
  rw [update,(multiply_exact ..).1,(multiply_exact ..).1]
  cases b <;>simp [decode,one_word]

theorem step_written (w mod_ z flag acc : Term k) (env : Fin k→ℕ) (m : ℤ→Bool) (v a x : Row (n+1)) (b : Bool)
    (width : w.eval env=n+1) (mf : mod_.eval env+(n+1)≤acc.eval env) (zf : z.eval env+(n+1)≤acc.eval env)
    (ff : flag.eval env<acc.eval env) (modWord : Encodes m (mod_.eval env) v) (zWord : Encodes m (z.eval env) a)
    (flagBit : m (flag.eval env)=b) (accWord : Encodes m (acc.eval env) x) :
    let out:=rows 0 m ((step w mod_ z flag acc).rows env)
    agree (acc.eval env) out m ∧ Encodes out (acc.eval env+stride (n+1)) (update v a x b) := by
  let p := acc.plus w; let sq := resultAddress w p; let f := sq.plus w; let t := f.plus w
  let m1 := rows 0 m ((clean w mod_ acc acc p).rows env)
  let m2 := rows 0 m1 ((factorCode w z flag f).rows env)
  have ps : p.eval env=acc.eval env+(n+1) := by change _+w.eval env=_;rw [width]
  have sqs : sq.eval env=p.eval env+totalMul (n+1) := by rw [product_location,width]
  have fs : f.eval env=sq.eval env+(n+1) := by change _+w.eval env=_;rw [width]
  have ts : t.eval env=f.eval env+(n+1) := by change _+w.eval env=_;rw [width]
  have res : (resultAddress w t).eval env=acc.eval env+stride (n+1) := by rw [product_location,width,ts,fs,sqs,ps]; unfold stride; omega
  have first := clean_product w mod_ acc acc p env m v x x width (by omega) modWord accWord accWord
  have multA : Encodes m1 (sq.eval env) (multiply v x x).1 := first.2
  have zfixed : Encodes m1 (z.eval env) a := keepWord first.1 (by omega) zWord
  have fixed : m1 (flag.eval env)=b := (first.1 _ (by omega)).trans flagBit
  have second := factor_written w z flag f env m1 a b width (by omega) (by omega) zfixed fixed
  have mod1 : Encodes m1 (mod_.eval env) v := keepWord first.1 (by omega) modWord
  have mod2 : Encodes m2 (mod_.eval env) v := keepWord second.1 (by omega) mod1
  have sq2 : Encodes m2 (sq.eval env) (multiply v x x).1 := keepWord second.1 (by omega) multA
  have third := clean_product w mod_ sq f t env m2 v _ _ width (by omega) mod2 sq2 second.2
  simp only [step,Family.rows,rows_append]
  refine ⟨fun i hi => (third.1 i (by omega)).trans ((second.1 i (by omega)).trans (first.1 i (by omega))),?_⟩
  exact res ▸ third.2

#print axioms step_written
end Paper7.GlobalParityModulusPowerStep
