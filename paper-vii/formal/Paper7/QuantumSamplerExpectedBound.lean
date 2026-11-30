import Paper7.QuantumSamplerPhysicalAverage

/-! The comparison polynomial has a finite geometric moment. Its
coefficient and degree are selected before every original circuit,
fair-prefix budget and deterministic observation horizon. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open QuantumOneWay
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators
theorem bounded_means [GateTariff] (C e:ℕ):∃J:ℝ,∃d:ℕ,0≤J ∧ ∀(D:Decider) (o:Fin D.k),
    LocalBudget D o C e→BootBudget D o C e→∀(z:CircuitInput) (timed:Bool) (N:ℕ),
    avg (horizon z N) (costSample timed D o z N)≤(marginalBill timed C e z:ℝ)+J*((z.file.length:ℝ)+1)^d:=by
  obtain ⟨A,d,pay⟩:=polynomial_rates C e
  let g:=fun s:ℕ=>((s:ℝ)+2)^d*(1/2:ℝ)^s
  let K:=∑'s,g s
  have nn:∀s,0≤g s:=fun s=>by dsimp [g];positivity
  have kpos:0≤K:=tsum_nonneg nn
  refine ⟨A*(1+K),d+1,by positivity,?_⟩
  intro D o run_ boot_ z timed N
  let L:=z.file.length;let l:ℝ:=(L:ℝ)+1;let n:ℝ:=z.n
  have pos:1≤l:=by dsimp [l];linarith [Nat.cast_nonneg (α:=ℝ) L]
  have nle:n≤l:=by have h:= (source_sizes z).1;dsimp [n,l,L];exact_mod_cast h.trans (Nat.le_succ _)
  have a:(overhead C e L 0:ℝ)≤A*l^d:=by
    have h:=pay L 0;simp only [Nat.zero_add,one_pow,mul_one] at h;dsimp only [l];exact_mod_cast h
  have upper (s:ℕ):(overhead C e L (s+1):ℝ)≤A*l^d*((s:ℝ)+2)^d:=by
    have h:=pay L (s+1);dsimp only [l];exact_mod_cast h
  let M:ℝ:=A*l^d
  have mp:0≤M:=by dsimp [M,l];positivity
  have term (s:ℕ):(overhead C e L (s+1):ℝ)*(n*(1/2:ℝ)^s)≤(M*n)*g s:=by
    apply (mul_le_mul_of_nonneg_right (upper s) (by dsimp [n];positivity)).trans_eq
    dsimp [g,M];ring
  have total:=Finset.sum_le_sum (s:=Finset.range N) (fun s _=>term s)
  rw [←Finset.mul_sum] at total
  have part:∑s∈Finset.range N,g s≤K:=(shifted_moment d).sum_le_tsum _ (fun s _=>nn s)
  have part':=(total.trans (mul_le_mul_of_nonneg_left part (by dsimp [n];positivity:0≤M*n)))
  have first:M≤M*l:=le_mul_of_one_le_right mp pos
  have second: M*n*K≤M*l*K:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left nle mp) kpos
  have obs:=prefix_average timed D o C e run_ boot_ z N
  change _≤(marginalBill timed C e z:ℝ)+↑(overhead C e L 0)+_ at obs
  calc
    _≤(marginalBill timed C e z:ℝ)+M+M*n*K:=obs.trans (add_le_add (add_le_add_left a _) part')
    _≤(marginalBill timed C e z:ℝ)+M*l+M*l*K:=add_le_add (add_le_add_left first _) second
    _=_:=by dsimp [M,l,L];rw [pow_succ];ring
#print axioms bounded_means
end Paper7.QuantumSamplingBranch
end
