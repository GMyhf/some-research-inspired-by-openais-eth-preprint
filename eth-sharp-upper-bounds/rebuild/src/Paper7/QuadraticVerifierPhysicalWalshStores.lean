import Paper7.QuadraticVerifierPhysicalWalshBytes
import Paper7.QuadraticVerifierPhysicalWalshWeight
import Paper7.QuadraticVerifierPhysicalWalshLine

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Cuboid Interpreter
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand

def Bits (m : ℤ→Bool) (limit start len : ℕ) (w : Power):Prop:=∀j<len,start+j<limit ∧ m (start+j:ℕ)=digit w j

theorem retain {old m : ℤ→Bool} {a len limit dst : ℕ} {w : Power} (bits:Bits old limit a len w)
    (prior:agree limit old m) (wide:limit≤dst):Bits m dst a len w:=by
  intro j hj;obtain ⟨small,b⟩:=bits j hj;exact ⟨small.trans_le wide,(prior _ small).symm.trans b⟩

def predT (i : Term k):Term k:=i.minus (.constant 1)
def memoryBit (a i : Term k):Formula k:=.bit (a.plus i)
theorem memory_bit (a i : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (bound len : ℕ) (w : Power)
    (store:Bits m bound (a.eval v) len w) (inside:i.eval v<len):(memoryBit a i).Yields v m bound (digit w (i.eval v)):=by
  have h:=store _ inside;exact bit_yields _ _ _ h.1 h.2

def advanceBit (M src mag i : Term k):Formula k:=
  let low:=whenEq i (.constant 0) (.fixed false) (memoryBit mag (predT i))
  Formula.choose (killed M src) (.fixed false) (Formula.choose (twice M src) low (memoryBit mag i))

theorem advance_value (M src mag i : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (bound len : ℕ) (q : Poly (n+1)) (w : Power)
    (row:Stored m bound (src.eval v) q) (store:Bits m bound (mag.eval v) len w) (dim:M.eval v=n) (inside:i.eval v<len):
    (advanceBit M src mag i).Yields v m bound (digit (advance (gain q) w) (i.eval v)):=by
  obtain ⟨tw,kill⟩:=gains M src v m bound q row dim
  have lower:(predT i).eval v=i.eval v-1:=rfl
  have bounded_:(predT i).eval v<len:=by rw [lower];omega
  have low:=lift_eq i (.constant 0) _ _ (fixed_yields false v m bound) (memory_bit mag (predT i) v m bound len w store bounded_)
  have ret:=choose_yields _ _ _ kill (fixed_yields false v m bound) (choose_yields _ _ _ tw low (memory_bit mag i v m bound len w store inside))
  refine ⟨ret.1,ret.2.trans ?_⟩
  rw [digit_step];simp only [decide_eq_true_eq,Term.eval,lower]

def writeNext (M src dest : Term k):Family k:=line (widthT M) dest (nextBit M.up.up.up src.up.up.up (column k))

theorem write_next (M src dest : Term k) (v : Fin k→ℕ) (old : ℤ→Bool) (q : Poly (n+1)) (dim:M.eval v=n)
    (data:Stored old (dest.eval v) (src.eval v) q):
    let out:=rows 0 old ((writeNext M src dest).rows v)
    Stored out (dest.eval v+polyCells n) (dest.eval v) (next q) ∧ agree (dest.eval v) out old:=by
  have size: (widthT M).eval v=polyCells n:=(width_value M v).trans (congrArg polyCells dim)
  have g:=written (widthT M) dest _ v old (Tape.atCell (next q)) (by
    intro m prior j hj;let V:=env v 0 0 j
    have a:=next_value M.up.up.up src.up.up.up (column k) V m (dest.eval v+j) q
      (by rw [show src.up.up.up.eval V=src.eval v from raised ..];exact lift_stored data prior (Nat.le_add_right ..))
      ((raised ..).trans dim) (by rw [show (column k).eval V=j from (selections ..).2.2];exact hj.trans_eq size)
    simpa only [V,(selections v 0 0 j).2.2] using a)
  refine ⟨?_,g.2⟩;intro j hj;exact ⟨by omega,g.1 j (hj.trans_eq size.symm)⟩

def writeWeight (W M src mag dest : Term k):Family k:=line W dest (advanceBit M.up.up.up src.up.up.up mag.up.up.up (column k))

theorem write_weight (W M src mag dest : Term k) (v : Fin k→ℕ) (old : ℤ→Bool) (q : Poly (n+1)) (w : Power)
    (data:Stored old (dest.eval v) (src.eval v) q) (store:Bits old (dest.eval v) (mag.eval v) (W.eval v) w) (dim:M.eval v=n):
    let out:=rows 0 old ((writeWeight W M src mag dest).rows v)
    Bits out (dest.eval v+W.eval v) (dest.eval v) (W.eval v) (advance (gain q) w) ∧ agree (dest.eval v) out old:=by
  have g:=written W dest _ v old (digit (advance (gain q) w)) (by
    intro m prior j hj;let V:=env v 0 0 j
    have a:=advance_value M.up.up.up src.up.up.up mag.up.up.up (column k) V m (dest.eval v+j) (W.eval v) q w
      (by rw [show src.up.up.up.eval V=src.eval v from raised ..];exact lift_stored data prior (Nat.le_add_right ..))
      (by rw [show mag.up.up.up.eval V=mag.eval v from raised ..];exact retain store prior (Nat.le_add_right ..))
      ((raised ..).trans dim) (by rw [show (column k).eval V=j from (selections ..).2.2];exact hj)
    simpa only [V,(selections v 0 0 j).2.2] using a)
  exact ⟨fun j hj=>⟨by omega,g.1 j hj⟩,g.2⟩

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.write_weight

