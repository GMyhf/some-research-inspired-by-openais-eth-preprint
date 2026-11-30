import Paper7.GlobalParityPhysicalFrobenius

/-! A complete polynomial-size ordinary program for one tried Frobenius
exponent. The result bit is read from the two computed Euclid output words. -/
namespace Paper7.GlobalParityPhysicalGcdTest
open GlobalParityPhysicalEuclid GlobalParityPhysicalEuclidRounds GlobalParityPhysicalFrobenius
open GlobalParityModularFrobenius GlobalParityModulusSelection GlobalParityModulusPowerStep GlobalParityWordEuclid
open NormalBarrier.BinaryModulus NormalBarrier.BinaryModulus.Physical NormalBarrier.QuotientRecovery.BinaryBasis
open QuadraticVerifier.RankReduction.Tape PermissionBareRecordRelation
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open scoped Classical

def h (w : Term k) := w.plus (.constant 1)
def r (w : Term k) := (w.plus w).plus (.constant 1)
def gcdStart (w root : Term k) := (location w root w).plus w
def gcdEnd (w root : Term k) := place (h w) (gcdStart w root) (r w)
def verdict (w root : Term k) := (gcdEnd w root).plus (twiceW (h w))
def offset (m : ℕ) := (m+totalMul m)*m + m + ((m+1)+(m+1))*(m+m+1) + ((m+1)+(m+1))

theorem verdict_value (w root : Term k) (env : Fin k→ℕ) :
    (verdict w root).eval env=root.eval env+offset (w.eval env) := by
  simp only [verdict,gcdEnd,gcdStart,place_value,location_value,offset,twiceW,h,r,Term.plus,Term.eval,Bin.eval,Nat.add_assoc]

def testRel (w root : Term k) : Rel k := let a:=gcdEnd w root;let k:=h w
  .or (highest k a (.constant 0)) (highest k (a.plus k) (.constant 0))

def code (w mod_ root len : Term k) : Family k :=
  let seed:=NativeGraphCounter.fill w root root (.pure_ (.eq index ((Term.constant 1).up)))
  let build:=pairInit w mod_ root (location w root len) (gcdStart w root)
  let clock:=many (h w) (gcdStart w root) (r w)
  let flag:=NativeGraphCounter.fill (.constant 1) (verdict w root) (verdict w root) (testRel w.up root.up)
  .seq seed (.seq (ladder w mod_ root len) (.seq build (.seq clock flag)))

set_option maxHeartbeats 900000 in
theorem tested (w mod_ root len : Term k) (env : Fin k→ℕ) (m : ℤ→Bool) (v : Row (n+1))
    (W : w.eval env=n+1) (positive : 1<n+1) (short : len.eval env≤n+1)
    (fit : mod_.eval env+(n+1)≤root.eval env) (md : Encodes m (mod_.eval env) v) :
    let out:=rows 0 m ((code w mod_ root len).rows env)
    agree (root.eval env) out m ∧ out ((verdict w root).eval env)=checkDegree v (len.eval env) := by
  let seed:=NativeGraphCounter.fill w root root (.pure_ (.eq index ((Term.constant 1).up)))
  let m1:=rows 0 m (seed.rows env);let x:=xWord v;let sq:=location w root len;let a:=gcdStart w root
  let f:=gcdEnd w root;let out:=verdict w root;let j:=len.eval env
  let build:=pairInit w mod_ root sq a;let clock:=many (h w) a (r w)
  let m2:=rows 0 m1 ((ladder w mod_ root len).rows env)
  let m3:=rows 0 m2 (build.rows env);let m4:=rows 0 m3 (clock.rows env)
  have first:=unit_fill w (.constant 1) root env m (⟨1,positive⟩:Fin (n+1)) W rfl
  have X : Encodes m1 (root.eval env) x := by change Encodes m1 _ (xWord v); rw [xword_at v positive]; exact first.2
  have M1 : Encodes m1 (mod_.eval env) v := keepWord first.1 fit md
  have second:=ladder_written w mod_ root len env m1 v W fit M1 X
  have sloc : sq.eval env=root.eval env+(n+1+totalMul (n+1))*j := by rw [location_value,W]
  have aloc : a.eval env=root.eval env+(n+1+totalMul (n+1))*(n+1)+(n+1) := by
    change (location w root w).eval env+w.eval env=_;rw [location_value,W]
  have sf : sq.eval env+(n+1)≤a.eval env := by have := Nat.mul_le_mul_left (n+1+totalMul (n+1)) short; dsimp [j] at sloc; omega
  have third:=pair_initialized w mod_ root sq a env m2 v j W (by omega) (by omega) sf
    (keepWord second.1 (by omega) M1) (keepWord second.1 le_rfl X) second.2
  let startPair:=(appendTop v 1,appendTop (difference v j) 0)
  have hw : (h w).eval env=n+1+1 := by change w.eval env+1=_;rw [W]
  have rw_ : (r w).eval env=2*(n+1)+1 := by change w.eval env+w.eval env+1=_;rw [W];omega
  have fourth:=many_written (h w) a (r w) env m3 startPair hw third.2.1 third.2.2
  let g:=GlobalParityWordEuclid.rounds startPair ((r w).eval env)
  have floc : f.eval env=a.eval env+(n+1+1+(n+1+1))*(r w).eval env := by change (place (h w) a (r w)).eval env=_; rw [place_value,hw]
  have oloc : out.eval env=f.eval env+(n+1+1+(n+1+1)) := by change _+((h w).eval env+(h w).eval env)=_;rw [hw]
  have left : Encodes m4 (f.eval env) g.1 := fourth.2.1
  have right : Encodes m4 (f.eval env+(n+1+1)) g.2 := fourth.2.2
  have fill:=NativeGraphCounter.filled (.constant 1) out out (testRel w.up root.up) env m4 le_rfl
  have zero:=fill.2 0 (by decide : 0<1)
  have flagValue : (testRel w.up root.up).holds (extend env 0) m4 (out.eval env) ↔ rowHeight g.1=1 ∨ rowHeight g.2=1 := by
    let t:=extend env 0;let k':=h w.up;let f':=gcdEnd w.up root.up
    have k0 : k'.eval t=n+1+1 := by change w.up.eval t+1=_;rw [Term.lifted,W]
    have f0 : f'.eval t=f.eval env := by
      simp only [f',f,t,gcdEnd,gcdStart,place_value,location_value,h,r,Term.plus,Term.eval,Bin.eval,Term.lifted]
    change (highest k' f' (.constant 0)).holds t m4 _ ∨ (highest k' (f'.plus k') (.constant 0)).holds t m4 _ ↔ _
    have ra : (f'.plus k').eval t=f.eval env+(n+1+1) := by change _+k'.eval t=_;rw [f0,k0]
    apply or_congr
    · exact highest_truth _ _ _ t m4 g.1 (0:Fin (n+1+1)) _ k0 rfl (by omega) (f0.symm ▸ left)
    · exact highest_truth _ _ _ t m4 g.2 (0:Fin (n+1+1)) _ k0 rfl (by omega) (ra.symm ▸ right)
  have equals : decide ((testRel w.up root.up).holds (extend env 0) m4 (out.eval env))=checkDegree v j := by
    apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq,flagValue]
    unfold checkDegree;rw [decide_eq_true_eq];change (rowHeight (GlobalParityWordEuclid.rounds startPair ((r w).eval env)).1=1 ∨ rowHeight (GlobalParityWordEuclid.rounds startPair ((r w).eval env)).2=1) ↔ _
    rw [rw_]
  simp only [code,Family.rows,rows_append]
  exact ⟨fun i hi=>(fill.1 i (by omega)).trans ((fourth.1 i (by omega)).trans ((third.1 i (by omega)).trans ((second.1 i (by omega)).trans (first.1 i hi)))),zero.trans equals⟩

#print axioms tested
end Paper7.GlobalParityPhysicalGcdTest
