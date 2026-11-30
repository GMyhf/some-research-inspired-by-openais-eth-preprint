import Paper7.AlgebraPermissionSparseOrdering
import Paper7.AlgebraPermissionSparseDegree
import Paper7.FinitePrecisionRadixUnscaled

/-! Minimal Newton product content at arbitrary attained nodes dominates
the full residue-alphabet factorial content. This follows by testing any
monic degree-j polynomial in the same Newton basis, whose j-th coefficient
is one. -/
namespace Paper7.SparseLoss
open Finset Polynomial SparseOrdering SparseRadix RadixGrid
variable {R D S:Type} [CommRing R] [IsDomain R] [Fintype S] [Nonempty S]
variable (allDiv:∀x y:R,x∣y ∨ y∣x) (z:S→R)

theorem top (P:R[X]) (mon:P.Monic) (n:ℕ) (le:n≤P.natDegree):(rest allDiv z P n).Monic:=by
  induction n with
  | zero=>exact mon
  | succ n ih=>
    have deg:0<(rest allDiv z P n).natDegree:=by rw [remainder_degree];omega
    have d:(rest allDiv z P n).degree≠0:=by
      rw [degree_eq_natDegree (ih (by omega)).ne_zero]
      exact_mod_cast Nat.ne_of_gt deg
    change (rest allDiv z P n /ₘ (X-C (node allDiv z n))).leadingCoeff=1
    rw [leadingCoeff_divByMonic_X_sub_C _ d]
    exact ih (by omega)

theorem top_coefficient (P:R[X]) (mon:P.Monic):coefficient allDiv z P P.natDegree=1:=by
  have one:rest allDiv z P P.natDegree=1:=eq_one_of_monic_natDegree_zero (top allDiv z P mon _ le_rfl) (by rw [remainder_degree,Nat.sub_self])
  simp [coefficient,one]

theorem universal (P:R[X]) (mon:P.Monic) (M:R) (h:∀s,M∣P.eval (z s)) (s:S):
    M∣(factor allDiv z P.natDegree).eval (z s):=by
  simpa only [top_coefficient allDiv z P mon,mul_one] using (laws allDiv z P M h P.natDegree).2 s

variable {π:R} [Fintype D] [Nonempty D] (sys:Digits π D)
omit [Nonempty D] in
include sys in
theorem blocks (j:ℕ) (s:S):π^(j/Fintype.card D)∣(factor allDiv z j).eval (z s):=by
  let q:=Fintype.card D
  let P: R[X]:=SparseDegree.block sys^(j/q)*X^(j%q)
  have mon:P.Monic:=((SparseDegree.monic sys).pow _).mul (monic_X.pow _)
  have deg:P.natDegree=j:=by
    simp only [P,natDegree_mul ((SparseDegree.monic sys).pow _).ne_zero (monic_X.pow _).ne_zero,natDegree_pow,SparseDegree.degree,natDegree_X,mul_one,q]
    exact Nat.div_add_mod' .. 
  have acts (x:S):π^(j/q)∣P.eval (z x):=by
    simp only [P,eval_mul,eval_pow,eval_X]
    exact (pow_dvd_pow_of_dvd (SparseDegree.block_content sys (z x)) _).mul_right _
  simpa only [deg] using universal allDiv z P mon (π^(j/q)) acts s

variable [IsLocalRing R]
theorem full_factorial (q:ℕ) (hq:1<q) (π:R) (hπ:IsLocalRing.residue R π=0)
    (digit:Fin q→R) (zero:digit (digitIndex q hq 0)=0)
    (sep:Function.Injective (fun d=>IsLocalRing.residue R (digit d)))
    (cover:∀x:R,∃d,π∣x-digit d) (j:ℕ) (s:S):
    π^(factorialLoss q j)∣(factor allDiv z j).eval (z s):=by
  let P:R[X]:=∏i∈range j,(X-C (RadixGrid.node q hq π digit i))
  have mon:P.Monic:=monic_prod_of_monic _ _ (fun _ _=>monic_X_sub_C _)
  have deg:P.natDegree=j:=by
    dsimp only [P]
    rw [natDegree_prod]
    · simp
    · intro i _;exact X_sub_C_ne_zero _
  have law (x:S):π^(factorialLoss q j)∣P.eval (z x):=by
    simpa only [P,eval_prod,eval_sub,eval_X,eval_C,productAt] using ball_product_divisible q hq π hπ digit zero sep cover j (z x)
  simpa only [deg] using universal allDiv z P mon (π^(factorialLoss q j)) law s

#print axioms top_coefficient
#print axioms blocks
#print axioms full_factorial
end Paper7.SparseLoss
