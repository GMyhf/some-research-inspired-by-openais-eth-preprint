import Paper7.QuadraticVerifierPhysicalColumns
import Paper7.QuadraticVerifierPhysicalSweep
import Paper7.WordMultiTapeCuboidReadOnly
import Paper7.WordMultiTapeUniformFamily

namespace Paper7.QuadraticVerifier.RankReduction.Physical
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Cuboid Interpreter
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand

def widthT (N : Term k):=((.constant 1 : Term k).plus N).plus (N.times N)
theorem width_value (N : Term k) (v : Fin k→ℕ):(widthT N).eval v=polyCells (N.eval v):=by
  simp only [widthT,Term.plus,Term.eval,Bin.eval,Term.times_value,polyCells]

def rowStart (base S W t r : Term k):=(base.plus (t.times (S.times W))).plus (r.times W)
theorem start_value (base S W t r : Term k) (v : Fin k→ℕ):
    (rowStart base S W t r).eval v=base.eval v+t.eval v*(S.eval v*W.eval v)+r.eval v*W.eval v:=by
  simp only [rowStart,Term.plus,Term.eval,Bin.eval,Term.times_value]

def altered (N p r start target j : Term k):Formula k:=
  let x:=Formula.bit (target.plus j);let y:=Formula.bit (start.plus j)
  whenLT p r (binary Bool.xor x (binary Bool.and (needed N start target) y)) x

theorem altered_value (N p r start target j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (bound : ℕ)
    (f : ℕ→Poly n) (dim:N.eval v=n) (sz:j.eval v<polyCells n)
    (P:Stored m bound (start.eval v) (f (p.eval v))) (R:Stored m bound (target.eval v) (f (r.eval v))):
    (altered N p r start target j).Yields v m bound (Tape.atCell (update f (p.eval v) (r.eval v)) (j.eval v)):=by
  have x:=stored_bit target j v m bound _ R sz;have y:=stored_bit start j v m bound _ P sz
  have ctrl:=needed_value N start target v m bound _ _ P R dim
  have out:=lift_lt p r _ _ (binary_results Bool.xor _ _ x (binary_results Bool.and _ _ ctrl y)) x
  by_cases h:p.eval v<r.eval v
  · simpa only [altered,update,if_pos h,cleared_bit] using out
  · simpa only [altered,update,if_neg h] using out

def codeCell (N S src base t r j : Term k):Formula k:=
  let W:=widthT N;let p:=t.minus (.constant 1)
  .branch t (.constant 0) (.bit ((src.plus (r.times W)).plus j))
    (altered N p r (rowStart base S W p p) (rowStart base S W p r) j)

def board (N S base : Term k):Grid k:=⟨base,S.plus (.constant 1),S,widthT N⟩
def pattern (N S src base : Term k):Formula (k+3):=codeCell N.up.up.up S.up.up.up src.up.up.up base.up.up.up (tick k) (level k) (column k)
def scratch (N S base : Term k):=base.plus ((S.plus (.constant 1)).times (S.times (widthT N)))
def machineRows (N S src base : Term k):Family k:=((table (board N S base) (pattern N S src base)).compile (scratch N S base))
def slots (f : ℕ→Poly n) (t r j : ℕ):=Tape.atCell (matrix f t r) j

theorem packed_view (m : ℤ→Bool) (b S : ℕ) (f : ℕ→Poly n) (t h j : ℕ) (r : ℕ) (small : r<S):
    Stored (Cuboid.view m b S (polyCells n) (slots f)) (index b S (polyCells n) (t+1) h j)
      (b+t*(S*polyCells n)+r*polyCells n) (matrix f t r):=by
  intro i hi
  exact ⟨before_next b S (polyCells n) t r i h j small hi,view_cell m b S (polyCells n) (slots f) t r i small hi⟩

theorem code_checked (N S src base t r j : Term k) (v : Fin k→ℕ) (old : ℤ→Bool) (f : ℕ→Poly n)
    (dim:N.eval v=n) (fit:(src.eval v)+(S.eval v)*polyCells n≤base.eval v)
    (ht:t.eval v≤S.eval v) (hr:r.eval v<S.eval v) (hj:j.eval v<polyCells n)
    (origin:∀row<S.eval v,∀i<polyCells n,old (src.eval v+row*polyCells n+i:ℕ)=Tape.atCell (f row) i):
    let b:=base.eval v;let h:=S.eval v;let t':=t.eval v;let r':=r.eval v;let j':=j.eval v
    let mem:=Cuboid.view old b h (polyCells n) (slots f)
    (codeCell N S src base t r j).Yields v mem (index b h (polyCells n) t' r' j') (slots f t' r' j'):=by
  let b:=base.eval v;let h:=S.eval v;let P:=polyCells n;let mem:=Cuboid.view old b h P (slots f)
  let d:=index b h P (t.eval v) (r.eval v) (j.eval v)
  unfold codeCell;apply branch_yields
  · intro eq_;change t.eval v=0 at eq_
    have within:src.eval v+r.eval v*P+j.eval v<b:=by
      have cap:=Nat.mul_le_mul_right P (Nat.succ_le_of_lt hr)
      rw [Nat.succ_mul] at cap;change src.eval v+S.eval v*P≤b at fit;change j.eval v<P at hj;omega
    have old_:=view_before old b h P (slots f) _ within
    have address:((src.plus (r.times (widthT N))).plus j).eval v=src.eval v+r.eval v*P+j.eval v:=by
      simp only [Term.plus,Term.eval,Bin.eval,Term.times_value,width_value,dim,P]
    apply bit_yields
    · rw [address];apply within.trans_le;unfold index;omega
    · rw [address,←old_,origin _ hr _ hj,eq_];rfl
  · intro ne;change t.eval v≠0 at ne
    let q:=t.eval v-1
    have tq:t.eval v=q+1:=by dsimp [q];omega
    have qh:q<h:=by dsimp [h];omega
    have pval:(t.minus (.constant 1)).eval v=q:=rfl
    have val:(widthT N).eval v=P:=(width_value N v).trans (congrArg polyCells dim)
    have prev (R : Term k) (small:R.eval v<h): Stored mem d ((rowStart base S (widthT N) (t.minus (.constant 1)) R).eval v) (matrix f q (R.eval v)):=by
      rw [start_value,val,pval]
      dsimp only [mem,d];rw [tq]
      exact packed_view old b h f q (r.eval v) (j.eval v) (R.eval v) small
    have l:=prev (t.minus (.constant 1)) qh;have right:=prev r hr
    have res:=altered_value N (t.minus (.constant 1)) r _ _ j v mem d (matrix f q) dim hj l right
    change (altered _ _ _ _ _ _).Yields v mem d (slots f (t.eval v) (r.eval v) (j.eval v))
    rw [tq];exact res

end Paper7.QuadraticVerifier.RankReduction.Physical
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.code_checked

