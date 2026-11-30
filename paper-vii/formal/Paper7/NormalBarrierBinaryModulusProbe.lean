import Paper7.NormalBarrierBinaryModulusTrace
import Paper7.NormalBarrierBinaryModulusSearch
import Paper7.NormalBarrierQuotientWinner

/-! The trace-slice probes themselves run on concrete binary words.
The abstract trace field enters the proof of linearity and surjectivity;
the executable definition uses only binary scans and register arithmetic. -/

namespace Paper7.NormalBarrier.BinaryModulus
open QuadraticVerifier QuotientRecovery QuotientRecovery.BinaryBasis TraceSlices
open scoped BigOperators

def point (m : Row (d+1)) (b a : X (d+1)) (w : ℕ) : Vector (F × ℕ) w :=
  let B := packed b
  let A := packed a
  Vector.ofFn (fun i : Fin w => traceBit m B A i.val)

def pointValue (m : Row (d+1)) (b a : X (d+1)) (w : ℕ) : X w :=
  let v := point m b a w
  fun i => (v[i.val]'i.isLt).1

theorem point_value (m : Row (d+1)) (b a : X (d+1)) (w : ℕ) (i : Fin w) :
    pointValue m b a w i=Algebra.trace F (AdjoinRoot (divisor m)) (chart m a*(chart m b)^i.val) := by
  change _=Algebra.trace F (AdjoinRoot _) (chartMap m a*(chartMap m b)^i.val)
  rw [chart_packed,chart_packed]
  simpa only [pointValue,point,Vector.getElem_ofFn] using (traceBit_exact m (packed b) (packed a) i.val).1

theorem point_cost (m : Row (d+1)) (b a : X (d+1)) (w : ℕ) :
    (∑i : Fin w,((point m b a w)[i.val]'i.isLt).2)≤w*(w*(d+1)+(d+1)^2) := by
  calc
    _ ≤ ∑_i : Fin w,(w*(d+1)+(d+1)^2) := Finset.sum_le_sum fun i _ => by
      simp only [point,Vector.getElem_ofFn,(traceBit_exact ..).2]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ i.isLt) _
    _ = _ := by simp

def bitMap (m : Row (d+1)) (b : X (d+1)) (w : ℕ) : X (d+1) →ₗ[F] X w where
  toFun a := pointValue m b a w
  map_add' a c := by funext i; simp only [Pi.add_apply,point_value,map_add,add_mul]
  map_smul' s a := by funext i; simp only [Pi.smul_apply,point_value,map_smul,smul_mul_assoc,RingHom.id_apply]

theorem bitMap_as_slice (m : Row (d+1)) [Fact (Irreducible (divisor m))] (b : X (d+1)) (w : ℕ) :
    bitMap m b w=slice (AdjoinRoot (divisor m)) (chart m) (chart m b) := by
  apply LinearMap.ext
  intro a
  funext i
  exact point_value m b a w i

theorem good_parameter (m : Row (d+1)) (irr : Irreducible (divisor m)) (C : X w → Bool) (hw : 0<w)
    (room : (2^(dimension C)-1)*(w-1)<2^(d+1)) : ∃b : X (d+1),Function.Surjective (signature C (bitMap m b w)) := by
  letI : Fact (Irreducible (divisor m)) := ⟨irr⟩
  let K := AdjoinRoot (divisor m)
  letI : Fintype K := Fintype.ofEquiv (X (d+1)) (chart m).toEquiv
  have card : Fintype.card K=2^(d+1) := (Fintype.card_congr (chart m).toEquiv).symm.trans (card_cube _)
  obtain ⟨z,_,good⟩ := Finset.exists_mem_notMem_of_card_lt_card (t:=Finset.univ) (s:=bad K (quotient C)) (by
    rw [Finset.card_univ,card]; exact (bad_bound K (quotient C) (quotient_onto C) hw).trans_lt room)
  let b := (chart m).symm z
  refine ⟨b,?_⟩
  rw [bitMap_as_slice,show chart m b=z from (chart m).apply_symm_apply _]
  exact (slice_onto K (quotient C) z good).comp (chart m).surjective

end Paper7.NormalBarrier.BinaryModulus

#print axioms Paper7.NormalBarrier.BinaryModulus.good_parameter
#print axioms Paper7.NormalBarrier.BinaryModulus.point_cost
