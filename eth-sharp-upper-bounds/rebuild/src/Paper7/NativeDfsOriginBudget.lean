import Paper7.NativeDfsOriginScaling
import Paper7.NativeHermiteOriginalRow

/-! The common workspace width is computed from the original parent
mesh. Both the exact two-integer row emitter and its local two-adic
loss fit it. Children keep the width of their own row. -/
noncomputable section
namespace Paper7.NativeDfsOrigin
open NativeHermiteMachine.Mesh NativeMesh NativeBudget HermiteEmitter TruncatedProbeMenu NativeCauchy FinitePrecision
open scoped BigOperators

abbrev Row (a u M:ℕ):=Σt:Points a u,Fin (count (height M u) t)

def numerator (i:Row a u M):ℤ:=(pair (height M u) i.1 i.2.val).1
def denominator (i:Row a u M):ℤ:=(pair (height M u) i.1 i.2.val).2*2^((a+1)*i.2.val)
def rowWidth (a u M:ℕ):ℕ:=
  let h:=height M u;let H:=h*u
  (outputWidth (2^(a+1)) H a+(a+1))*H+8*h*2^a+8*M*(a+1)+1

theorem loss_small (t:Points a u):extra M t≤rowWidth a u M:=by
  have scale_:scale t≤2^a:=Nat.div_le_self _ _
  have bound:=Nat.mul_le_mul_left (8*height M u) scale_
  dsimp only [extra,rowWidth];omega

theorem denom_small (i:Row a u M):(denominator i).natAbs≤2^(rowWidth a u M):=by
  let h:=height M u;let H:=h*u;let n:=count h i.1;let W:=outputWidth (2^(a+1)) H a*n
  let k:=(a+1)*i.2.val;let p:=pair h i.1 i.2.val
  have den:2*p.2.natAbs<2^W:=(pair_bound h i.1 i.2).2
  have bound:n≤H:=by
    change count h i.1≤h*u;rw [←chosen_order h i.1];exact bounded_order ..
  have jj:i.2.val≤H:=i.2.isLt.le.trans bound
  have room:W+k≤rowWidth a u M:=by
    have A:=Nat.mul_le_mul_left (outputWidth (2^(a+1)) H a) bound
    have B:=Nat.mul_le_mul_left (a+1) jj
    dsimp only [rowWidth];change W+k≤(outputWidth (2^(a+1)) H a+(a+1))*H+8*h*2^a+8*M*(a+1)+1
    rw [Nat.add_mul];dsimp only [W,k];omega
  have abs_:p.2.natAbs≤2^W:=by omega
  have pow_:(2^k:ℤ).natAbs=2^k:=by simp
  change (p.2*2^k).natAbs≤_
  rw [Int.natAbs_mul,pow_]
  exact (Nat.mul_le_mul_right (2^k) abs_).trans ((pow_add 2 W k).symm.le.trans (Nat.pow_le_pow_right (by decide) room))

theorem original_bounds (hu:u≤M) (i:Row a u M):
    denominator i≠0 ∧ (denominator i).natAbs≤2^(rowWidth a u M) ∧ extra M i.1≤rowWidth a u M ∧
      NativeBudget.activeRow M i.1 i.2=(numerator i:ℚ)/(denominator i:ℚ) ∧
      (2:ℚ)^(extra M i.1)*((numerator i:ℚ)/(denominator i:ℚ))∈NativeIntegral.O:=by
  obtain ⟨ne,frac⟩:=original_row M i.1 i.2
  refine ⟨ne,denom_small i,loss_small i.1,frac,?_⟩
  change (2:ℚ)^(extra M i.1)*((numerator i:ℚ)/(denominator i:ℚ))∈NativeIntegral.O
  rw [←show NativeBudget.activeRow M i.1 i.2=(numerator i:ℚ)/(denominator i:ℚ) from frac]
  exact row_budget i.1 hu i.2
end Paper7.NativeDfsOrigin
#print axioms Paper7.NativeDfsOrigin.original_bounds
