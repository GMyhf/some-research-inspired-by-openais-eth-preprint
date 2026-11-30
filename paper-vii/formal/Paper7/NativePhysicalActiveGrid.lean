import Paper7.AlgebraNativePrintedParameters

/-! Use the original printed floors, the degree ratio and the actual
leaf threshold. The entire padded label grid fits every active edge
count. The physical packet compiler therefore needs no separately
supplied upper bound for its dyadic side or its mode dimensions. -/
set_option exponentiation.threshold 1010
namespace Paper7.NativePhysicalSlots.File
open Finset NativePrinted
open scoped BigOperators

theorem scaled_exponent (lam depth:ℕ):131072*NativePrinted.exponent lam depth≤4*lam:=by
  have run:=halves (lam/131072) (depth+1)
  have sum_:(∑j∈range (depth+1),levels lam j)=∑j∈range (depth+1),(lam/131072)/2^j:=by
    apply sum_congr rfl;intro j _;exact (Nat.div_div_eq_div_mul lam 131072 (2^j)).symm
  have floor_:=Nat.div_mul_le_self lam 131072
  rw [NativePrinted.exponent,sum_];omega

theorem class_power (lam depth:ℕ):
    let a:=NativePrinted.exponent lam depth
    (2^a*64^(2*a))^1000≤2^lam:=by
  let a:=NativePrinted.exponent lam depth
  have terms:=scaled_exponent lam depth;change 131072*a≤4*lam at terms
  have angle:1000*(a+6*(2*a))≤lam:=by omega
  have labels:64^(2*a)=(2:ℕ)^(6*(2*a)):=
    (pow_mul (2:ℕ) 6 (2*a)).symm
  dsimp only;change (2^a*64^(2*a))^1000≤2^lam
  rw [labels,←pow_add,←pow_mul,Nat.mul_comm _ 1000]
  exact Nat.pow_le_pow_right (by decide) angle

theorem active_grid (s δ depth m:ℕ) (positive:0<(s/δ).log2) (active:NativePrinted.leafThreshold s (s/δ).log2<m):
    let lam:=(s/δ).log2;let a:=NativePrinted.exponent lam depth
    (2^a*64^(2*a))^1000≤s/δ ∧ 2^a*64^(2*a)≤m ∧ 2^a≤m:=by
  let R:=s/δ;let lam:=R.log2;let a:=NativePrinted.exponent lam depth;let packet:=2^a*64^(2*a)
  have Rpos:R≠0:=by intro no;change 0<R.log2 at positive;rw [no] at positive;exact (by decide:¬0<(0:ℕ).log2) positive
  have lp:2^lam≤R:=by change 2^R.log2≤R;rw [Nat.log2_eq_log_two];exact Nat.pow_log_le_self 2 Rpos
  have whole:packet^1000≤R:=(class_power lam depth).trans lp
  have nz:0<packet:=by dsimp [packet];positivity
  have sideSq:packet*packet≤s:=by
    rw [←pow_two];exact (Nat.pow_le_pow_right nz (by decide:2≤1000)).trans (whole.trans (Nat.div_le_self ..))
  let root:=Nat.sqrt lam
  have rootSq:root*root≤s:=(Nat.sqrt_le _).trans ((Nat.log2_le_self _).trans (Nat.div_le_self ..))
  have prod:packet*root≤s:=by
    rcases le_total root packet with h|h
    · exact (Nat.mul_le_mul_left _ h).trans sideSq
    · exact (Nat.mul_le_mul_right _ h).trans rootSq
  have rootpos:0<root:=Nat.sqrt_pos.mpr positive
  have quotient:packet≤s/root:=(Nat.le_div_iff_mul_le rootpos).mpr prod
  have leaves:s/root≤leafThreshold s lam:=by
    apply Nat.div_le_div_right;change s≤s+root-1;omega
  have all_:packet≤m:=quotient.trans (leaves.trans active.le)
  exact ⟨whole,all_,(Nat.le_mul_of_pos_right _ (by positivity:0<(64:ℕ)^(2*a))).trans all_⟩

end Paper7.NativePhysicalSlots.File
#print axioms Paper7.NativePhysicalSlots.File.active_grid
