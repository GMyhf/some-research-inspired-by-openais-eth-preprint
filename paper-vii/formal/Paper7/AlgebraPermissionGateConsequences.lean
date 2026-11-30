import Paper7.AlgebraPermissionGateGrowth

/-! A polynomial-size signed execution forces a factorial-scale
number of distinct canceled monomials; positive Hamiltonian support
alone costs exponentially many genuine gates. -/
namespace Paper7.PermissionGateConsequences
open Finset Filter MvPolynomial TreeDescent SharedCircuit CopyCuts PermissionCycleMonomials
open PermissionGateContexts PermissionGatePrice PermissionGateGrowth
open scoped Classical
noncomputable section
variable {N:ℕ}(large:4≤N){K:Type}[Field K][LinearOrder K][IsStrictOrderedRing K]

theorem support_price (p:Circuit K (Edge N) Unit)(safe:PermissionPositiveCircuit.safe p)
    (support:(p.evalMap C X ()).support=family (by omega:2≤N)):2^(N/3-1)≤p.gates:=by
  have big:2≤N:=by omega
  have hom:(p.evalMap C X ()).IsHomogeneous N:=by
    intro m nz
    have degree:=sameDegree big (m:=m) (support ▸ (mem_support_iff.mpr nz))
    rw [Finsupp.degree_eq_weight_one] at degree;exact degree
  have price:=PermissionGatePrice.positive large p safe hom (le_of_eq support.symm)
  have zero:contaminated big (p.evalMap C X ())=0:=by simp [contaminated,support]
  rw [zero] at price
  have r:=rational large price
  have g:((2:ℕ)^(N/3-1):ℚ)≤p.gates:=by simpa only [Nat.cast_zero,zero_div,add_zero,mul_one] using r.2.trans r.1
  exact_mod_cast g

theorem dominates (A d:ℕ):∀ᶠN:ℕ in atTop,2*A*(N+1)^d≤2^(N/3-1):=by
  let B:ℕ:=2*(A+1)*12^d
  have pos:0<(B:ℝ):=by dsimp [B];positivity
  have lim:= (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num:(1:ℝ)<2)).eventually
    (gt_mem_nhds (one_div_pos.mpr pos))
  obtain ⟨k0,hk⟩:=eventually_atTop.mp lim
  filter_upwards [eventually_ge_atTop (max 12 (3*(k0+1)))] with N hN
  let k:=N/3-1
  have lo:12≤N:=(le_max_left ..).trans hN
  have hi:3*(k0+1)≤N:=(le_max_right ..).trans hN
  have h:=hk k (by dsimp [k];omega)
  change (k:ℝ)^d/(2:ℝ)^k<1/(B:ℝ) at h
  rw [div_lt_div_iff₀ (by positivity) pos,one_mul] at h
  have real:(B:ℝ)*(k:ℝ)^d<(2:ℝ)^k:=by linarith only [h]
  have nat:B*k^d<2^k:=by exact_mod_cast real
  have range_:N+1≤12*k:=by dsimp [k];omega
  have sz:=Nat.mul_le_mul_left (2*A) (Nat.pow_le_pow_left range_ d)
  rw [Nat.mul_pow] at sz
  exact sz.trans (le_trans (by dsimp [B];nlinarith only [Nat.zero_le (12^d*k^d)]) nat.le)

theorem polynomial_signed (A d:ℕ):∀ᶠN:ℕ in atTop,∀(K:Type)[Field K][LinearOrder K][IsStrictOrderedRing K]
    (s:ℕ)(P:Program (ArithGate (Edge N) K) s)(z:Fin s)(big:2≤N),
    s≤A*(N+1)^d→homogeneousComponent N (P.formal.values X z)=PermissionCycleMonomials.formal big→
    (N/8)^(N/8)≤contaminated big (part P z):=by
  filter_upwards [dominates (12*A) (d+2),eventually_ge_atTop 4] with N sz hn
  intro K _ _ _ s P z big budget target
  obtain ⟨cost_,price,_⟩:=signed hn P z target
  have top:cost P z≤12*A*(N+1)^(d+2):=by
    calc
      cost P z≤12*s*(N+1)^2:=cost_
      _≤12*(A*(N+1)^d)*(N+1)^2:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ budget)
      _=12*A*(N+1)^(d+2):=by rw [pow_add];ring
  have cheap:2*cost P z≤2^(N/3-1):=(Nat.mul_le_mul_left 2 top).trans (by simpa only [mul_assoc] using sz)
  have many_:=many hn price cheap;exact many_.1.trans many_.2

#print axioms support_price
#print axioms polynomial_signed
end
end Paper7.PermissionGateConsequences
