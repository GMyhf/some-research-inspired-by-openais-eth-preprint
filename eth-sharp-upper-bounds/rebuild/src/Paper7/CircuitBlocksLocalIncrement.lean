import Paper7.QuadraticVerifierPhysicalMaskIncrement
import Paper7.NativeFamilyGuardTemplate

namespace Paper7.CircuitBlocks.Boundary.BlockEntry
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open QuadraticVerifier.RankReduction.Physical.Walsh

def Number (m:ℤ→Bool) (pos width n:ℕ):Prop:=∀i:Fin width,m (pos+i.val:ℕ)=n.testBit i.val

theorem Number.bounded {m:ℤ→Bool} {pos width n b:ℕ} (h:Number m pos width n) (fit:pos+width≤b):
    Mask m b pos (character width n):=by
  intro i;have hi:=i.isLt;exact ⟨by omega,(h i).trans (character_bit width n i).symm⟩

theorem numeric_mask {m:ℤ→Bool} {pos width n b:ℕ} (h:Mask m b pos (character width n)):Number m pos width n:=
  fun i=>(h i).2.trans (character_bit width n i)

def addVote (L pos flag:Term k):Family k:=
  NativeFamilyGuard.template (advanceMask L pos (flag.plus (.constant 1))) flag

theorem voted (L pos flag:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (n:ℕ) (small:n<2^(L.eval v))
    (positive:0<pos.eval v) (fit:pos.eval v+L.eval v≤flag.eval v) (bits:Number m (pos.eval v) (L.eval v) n):
    let out:=rows 0 m ((addVote L pos flag).rows v)
    Number out (pos.eval v) (L.eval v) (n+(m (flag.eval v)).toNat) ∧
    ∀j≤flag.eval v,j≠0→(j<pos.eval v ∨ pos.eval v+L.eval v≤j)→ out j=m j:=by
  let R:=flag.plus (.constant 1)
  let A:=advanceMask L pos R
  let out:=rows 0 m ((addVote L pos flag).rows v)
  have top:R.eval v=flag.eval v+1:=rfl
  have guard_ (j:ℕ) (hj:j≤flag.eval v):out j=if m (flag.eval v) then rows 0 m (A.rows v) j else m j:=by
    apply NativeFamilyGuard.executed
    change j<(NativeFamilyBounds.feeTerm _ _).eval v+(flag.eval v+1);omega
  have within:pos.eval v+L.eval v≤R.eval v:=by rw [top];omega
  obtain ⟨_,up,other⟩:=incremented L pos R v m (L.eval v) n rfl small positive within (bits.bounded within)
  have actual:=numeric_mask up
  constructor
  · intro i;have hi:=i.isLt
    change out (pos.eval v+i.val:ℕ)=_
    rw [guard_ _ (by omega)]
    cases eq:m (flag.eval v) with
    | false=>simpa only [Bool.false_eq_true,if_false,Bool.toNat_false,Nat.add_zero] using bits i
    | true=>simpa only [if_true,Bool.toNat_true] using actual i
  · intro j hj ne side;change out j=m j;rw [guard_ j hj]
    split
    · exact other j (by rw [top];omega) ne side
    · rfl

def twoCounters (L acc H mask flag:Term k):Family k:=
  .seq (addVote L acc flag) (advanceMask H mask (flag.plus (.constant 1)))

theorem counted_step (L acc H mask flag:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (n x:ℕ)
    (nfit:n<2^(L.eval v)) (xfit:x<2^(H.eval v)) (start:0<acc.eval v)
    (apart:acc.eval v+L.eval v≤mask.eval v) (nonzero:0<mask.eval v) (limit:mask.eval v+H.eval v≤flag.eval v)
    (count_:Number m (acc.eval v) (L.eval v) n) (mask_:Number m (mask.eval v) (H.eval v) x):
    let out:=rows 0 m ((twoCounters L acc H mask flag).rows v)
    out 0=decide (x+1=2^(H.eval v)) ∧ Number out (mask.eval v) (H.eval v) (x+1) ∧
    Number out (acc.eval v) (L.eval v) (n+(m (flag.eval v)).toNat) ∧
    ∀j≤flag.eval v,j≠0→(j<acc.eval v ∨ acc.eval v+L.eval v≤j)→
      (j<mask.eval v ∨ mask.eval v+H.eval v≤j)→ out j=m j:=by
  let mid:=rows 0 m ((addVote L acc flag).rows v)
  let base:=flag.plus (.constant 1)
  have cap:base.eval v=flag.eval v+1:=rfl
  obtain ⟨sum_,rest⟩:=voted L acc flag v m n nfit start (by omega) count_
  have stored:Number mid (mask.eval v) (H.eval v) x:=by
    intro i;have hi:=i.isLt;exact (rest _ (by omega) (by omega) (Or.inr (by omega))).trans (mask_ i)
  have fits:mask.eval v+H.eval v≤base.eval v:=by rw [cap];omega
  obtain ⟨stop,new_,unchanged⟩:=incremented H mask base v mid (H.eval v) x rfl xfit nonzero fits (stored.bounded fits)
  simp only [twoCounters,Family.rows,Flat.rows_append]
  refine ⟨stop,numeric_mask new_,?_,?_⟩
  · intro i;have hi:=i.isLt
    exact (unchanged _ (by rw [cap];omega) (by omega) (Or.inl (by omega))).trans (sum_ i)
  · intro j hj nz outA outM
    exact (unchanged j (by rw [cap];omega) nz outM).trans (rest j hj nz outA)

end Paper7.CircuitBlocks.Boundary.BlockEntry
#print axioms Paper7.CircuitBlocks.Boundary.BlockEntry.counted_step

