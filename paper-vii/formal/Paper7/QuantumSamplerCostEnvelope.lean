import Paper7.QuantumSamplerStoppedClock

/-! The polynomial comparison envelope depends on the original source
length and the local truncation depth. The separate deterministic
marginal term is incurred at most once per original measured bit. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
def paidTotal [GateTariff] (C e:ℕ) (z:CircuitInput):=z.n*core C e z.original
def overhead (C e L s:ℕ):=openFee C e L+(L+L*s+1)*basic C e (2*L+L*s)+(s+1)
theorem rates [GateTariff] (C e:ℕ) (z:CircuitInput) (s:ℕ):
    instant C e z (z.n*s)≤paidTotal C e z+overhead C e z.file.length s ∧
    peak C e z (z.n*s)≤overhead C e z.file.length s:=by
  let L:=z.file.length;let n:=z.n;let k:=n*s
  have sz:=source_sizes z;have n_:n≤L:=sz.1
  have a:rawSize z.original≤2*L:=by dsimp only [L];omega
  have b:k≤L*s:=Nat.mul_le_mul_right s n_
  have small:rawSize z.original+k≤2*L+L*s:=Nat.add_le_add a b
  have mono (a b:ℕ) (h:a≤b):basic C e a≤basic C e b:=by
    unfold basic
    exact Nat.add_le_add (Nat.mul_le_mul_left 120 (Nat.add_le_add_right (Nat.mul_le_mul_left 490 (Nat.add_le_add_right h 1)) 1))
      (Nat.mul_le_mul_left 28 (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) e)))
  have lift:=mono _ _ small
  have prod:=Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add n_ b) 1) lift
  have large:basic C e (2*L+L*s)≤(L+L*s+1)*basic C e (2*L+L*s):=Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
  constructor
  · change openFee C e L+(n+k+1)*basic C e (rawSize z.original+k)+paidTotal C e z≤paidTotal C e z+overhead C e L s
    unfold overhead;omega
  · change max (openFee C e L) (basic C e (rawSize z.original+k))≤overhead C e L s
    unfold overhead;omega
theorem polynomial_rates (C e:ℕ):∃A d:ℕ,∀L s:ℕ,overhead C e L s≤A*(L+1)^d*(s+1)^d:=by
  let g:=fun x=>openFee C e x+(2*x+1)*basic C e (3*x)+(x+1)
  have poly_:ReductionLanguages.PolyBound g:=by
    unfold g openFee basic
    repeat' first|exact ReductionLanguages.PolyBound.identity|apply ReductionLanguages.PolyBound.constant|apply ReductionLanguages.PolyBound.add|apply ReductionLanguages.PolyBound.mul|apply ReductionLanguages.PolyBound.pow
  obtain ⟨B,d,pay⟩:=poly_
  refine ⟨B*2^d,d,?_⟩
  intro L s;let X:=(L+1)*(s+1)
  have ls:L*s≤X:=Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  have l:L≤X:=(Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _))
  have t:s≤X:=(Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))
  have x:0<X:=Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
  have p:L+L*s+1≤2*X+1:=by omega
  have q:2*L+L*s≤3*X:=by omega
  have fun1:openFee C e L≤openFee C e X:=by
    have a:=Nat.pow_le_pow_left (Nat.add_le_add_right l 1) e
    have b:=Nat.mul_le_mul_left C a;unfold openFee;omega
  have fun2:basic C e (2*L+L*s)≤basic C e (3*X):=by
    have a:=Nat.pow_le_pow_left (Nat.add_le_add_right q 1) e
    have b:=Nat.mul_le_mul_left C a;unfold basic;omega
  have h:overhead C e L s≤g X:=Nat.add_le_add (Nat.add_le_add fun1 (Nat.mul_le_mul p fun2)) (Nat.add_le_add_right t 1)
  have hh:=h.trans (pay X)
  have cap:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (show X+1≤2*X by omega) d)
  apply (hh.trans cap).trans_eq
  dsimp only [X];simp only [mul_pow];ring
#print axioms polynomial_rates
end Paper7.QuantumSamplingBranch
end
