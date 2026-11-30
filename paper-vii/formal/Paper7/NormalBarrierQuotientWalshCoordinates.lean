import Paper7.NormalBarrierQuotientSliceTable
import Paper7.NormalBarrierTracePhysicalFieldOrder
import Paper7.NormalBarrierWalshPhysicalOrder

/-! The physical binary counter visits least-significant coordinates
first. Reversal is an explicit invertible linear change of chart, so
its ordinary truth bytes are in precisely the Walsh program's order. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Coordinates
open QuadraticVerifier QuadraticVerifier.RankReduction.Physical.Walsh
open BinaryModulus BinaryModulus.Physical BinaryModulus.Physical.Voting

def reverse_ (k : ℕ) : X k ≃ₗ[F] X k where
  toFun x i := x i.rev
  invFun x i := x i.rev
  left_inv x := funext (fun i => congrArg x (Fin.rev_rev i))
  right_inv x := funext (fun i => congrArg x (Fin.rev_rev i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def big (k j : ℕ) : X k := reverse_ k (character k j)

theorem block (k j : ℕ) (small : j<2^k) (v : Fin 2) :
    big (k+1) (2^k*v.val+j) = Fin.cons (v:F) (big k j) := by
  funext i
  refine Fin.cases ?_ (fun s => ?_) i
  · change (if (2^k*v.val+j).testBit (Fin.rev (0:Fin (k+1))).val then 1 else 0) = v
    rw [Fin.rev_zero,Fin.val_last,Nat.testBit_two_pow_mul_add v.val small]
    fin_cases v <;> simp
  · change (if (2^k*v.val+j).testBit s.succ.rev.val then 1 else 0) = if j.testBit s.rev.val then 1 else 0
    rw [Fin.rev_succ,Nat.testBit_two_pow_mul_add v.val small]
    simp only [Fin.coe_castSucc,s.rev.isLt,if_true]

theorem cube_order (k : ℕ) : cube k=(List.range (2^k)).map (big k) := by
  induction k with
  | zero => exact congrArg (fun x : X 0 => [x]) (Subsingleton.elim 0 (big 0 0))
  | succ k ih =>
    rw [cube,ih,show 2^(k+1)=2^k+2^k by rw [pow_succ];omega,List.range_add]
    simp only [List.map_append,List.map_map]
    apply congrArg₂ List.append
    · apply List.map_congr_left
      intro i hi
      simpa only [Function.comp_apply,Fin.val_zero,Nat.mul_zero,Nat.zero_add] using (block k i (List.mem_range.mp hi) 0).symm
    · apply List.map_congr_left
      intro i hi
      simpa only [Function.comp_apply,Fin.val_one,Nat.mul_one] using (block k i (List.mem_range.mp hi) 1).symm

def chart_ (p : Problem) := (reverse_ (k p)).trans (chart p.m)
def form_ (p : Problem) [Fact (Irreducible (divisor p.m))] (j : ℕ) :=
  FieldOrder.predicate p ∘ slice (FieldOrder.K p) (chart_ p) (FieldOrder.element p j)

theorem source (p : Problem) [Fact (Irreducible (divisor p.m))] (j : ℕ) :
    Slice.Table.truth (slice_ p j)=(cube (k p)).map (form_ p j) := by
  change (List.range (2^k p)).map (Slice.sample (slice_ p j)) = _
  rw [cube_order,List.map_map]
  apply List.map_congr_left
  intro i _
  have invol : reverse_ (k p) (big (k p) i) = character (k p) i :=
    funext (fun h => congrArg (character (k p) i) (Fin.rev_rev h))
  change Slice.sample (slice_ p j) i = FieldOrder.predicate p (TraceSlices.probe (FieldOrder.K p)
    (FieldOrder.element p j) (chart p.m (reverse_ (k p) (big (k p) i))))
  rw [invol];exact FieldOrder.physical_point p j i

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Coordinates

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Coordinates.source
