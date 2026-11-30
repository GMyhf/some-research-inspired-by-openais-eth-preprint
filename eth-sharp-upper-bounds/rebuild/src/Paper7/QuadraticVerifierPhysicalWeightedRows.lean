import Paper7.QuadraticVerifierPhysicalWeighted
import Paper7.QuadraticVerifierPhysicalWalshStores

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Cuboid Interpreter
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand

def Mask (m : ℤ→Bool) (limit base : ℕ) (x : X r):Prop:=∀i : Fin r,base+i.val<limit ∧ m (base+i.val:ℕ)=Tape.bit (x i)

theorem mask_lift {old m : ℤ→Bool} {u v a : ℕ} {x : X r} (h:Mask old u a x) (same:agree u old m) (hi:u≤v):Mask m v a x:=by
  intro i;obtain ⟨small,yes⟩:=h i;exact ⟨small.trans_le hi,(same _ small).symm.trans yes⟩

def mixedBit (src prev mask_ ord j : Term k):Formula k:=binary Bool.xor (.bit (prev.plus j))
  (binary Bool.and (.bit (mask_.plus ord)) (.bit (src.plus j)))

theorem mixed_value (src prev mask_ ord j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (bound : ℕ)
    (qs : Fin r→Poly n) (x : X r) (i : Fin r) (iv:ord.eval v=i.val)
    (orig:Stored m bound (src.eval v) (qs i)) (old:Stored m bound (prev.eval v) (portion qs x i.val))
    (ms:Mask m bound (mask_.eval v) x) (small:j.eval v<polyCells n):
    (mixedBit src prev mask_ ord j).Yields v m bound (Tape.atCell (portion qs x (i.val+1)) (j.eval v)):=by
  rw [portion_cell qs x i _ small]
  have active:(Formula.bit (mask_.plus ord)).Yields v m bound (Tape.bit (x i)):=by
    apply bit_yields
    · change mask_.eval v+ord.eval v<bound;rw [iv];exact (ms i).1
    · change m (mask_.eval v+ord.eval v:ℕ)=_;rw [iv];exact (ms i).2
  exact binary_results _ _ _ (stored_bit prev j v m bound _ old small) (binary_results _ _ _ active (stored_bit src j v m bound _ orig small))

def blendAt (N start t : Term k):=start.plus (t.times (widthT N))
theorem blend_eq (N start t : Term k) (v : Fin k→ℕ):(blendAt N start t).eval v=start.eval v+t.eval v*polyCells (N.eval v):=by
  simp only [blendAt,Term.plus,Term.eval,Bin.eval,Term.times_value,width_value]

def paintRow (N src prev mask_ ord dest : Term k):Family k:=line (widthT N) dest
  (mixedBit src.up.up.up prev.up.up.up mask_.up.up.up ord.up.up.up (column k))

theorem paint_row (N src prev mask_ ord dest : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (qs : Fin r→Poly n) (x : X r) (i : Fin r)
    (dim:N.eval v=n) (iv:ord.eval v=i.val) (orig:Stored m (dest.eval v) (src.eval v) (qs i))
    (old:Stored m (dest.eval v) (prev.eval v) (portion qs x i.val)) (maskFit:Mask m (dest.eval v) (mask_.eval v) x):
    let out:=rows 0 m ((paintRow N src prev mask_ ord dest).rows v)
    Stored out (dest.eval v+polyCells n) (dest.eval v) (portion qs x (i.val+1)) ∧ agree (dest.eval v) out m:=by
  have width:(widthT N).eval v=polyCells n:=(width_value N v).trans (congrArg polyCells dim)
  have path:=written (widthT N) dest _ v m (Tape.atCell (portion qs x (i.val+1))) (by
    intro mem same j hj;let V:=env v 0 0 j;let b:=dest.eval v+j
    have output:=mixed_value src.up.up.up prev.up.up.up mask_.up.up.up ord.up.up.up (column k) V mem b qs x i ((raised ..).trans iv)
      (by rw [show src.up.up.up.eval V=src.eval v from raised ..];exact lift_stored orig same (Nat.le_add_right ..))
      (by rw [show prev.up.up.up.eval V=prev.eval v from raised ..];exact lift_stored old same (Nat.le_add_right ..))
      (by rw [show mask_.up.up.up.eval V=mask_.eval v from raised ..];exact mask_lift maskFit same (Nat.le_add_right ..)) (by rw [show (column k).eval V=j from (selections ..).2.2];exact hj.trans_eq width)
    simpa only [V,(selections v 0 0 j).2.2] using output)
  exact ⟨fun j hj=>⟨by omega,path.1 j (hj.trans_eq width.symm)⟩,path.2⟩

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.paint_row

