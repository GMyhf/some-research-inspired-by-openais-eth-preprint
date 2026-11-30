import Paper7.AlgebraPermissionDNNFLower

/-! Uniform exponential DNNF size on all sufficiently large physical
instances, allowing arbitrary existential auxiliary labels. -/
namespace Paper7.PermissionDNNFGrowth
open Filter DNNF CopyCuts PermissionDNNFLower PermissionGateConsequences
open scoped Classical
noncomputable section
def overhead (N:ℕ):ℕ:=64*(N+1)^4
theorem room:∀ᶠN:ℕ in atTop,overhead N*2^(N/8)≤2^(N/3-1):=by
  obtain ⟨q0,hq⟩:=eventually_atTop.mp (dominates 512 4)
  filter_upwards [eventually_ge_atTop (max 12 (2*q0))] with N hN
  have lo:12≤N:=(le_max_left ..).trans hN
  have hi:2*q0≤N:=(le_max_right ..).trans hN
  let k:=N/2
  have exp:(k/3-1)+N/8≤N/3-1:=by dsimp [k];omega
  have step:=hq k (by dsimp [k];omega)
  have side:N+1≤2*(k+1):=by dsimp [k];omega
  have mult:=Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left side 4)
  have core:overhead N≤2^(k/3-1):=mult.trans (le_trans (by rw [Nat.mul_pow];norm_num;omega) step)
  exact (Nat.mul_le_mul_right (2^(N/8)) core).trans ((pow_add 2 (k/3-1) (N/8)).symm.le.trans (Nat.pow_le_pow_right (by decide) exp))

theorem ordinary:∀ᶠN:ℕ in atTop,∀(K:ℕ)(root:Fin N)(copy:Fin K)(W:Type)[DecidableEq W](g:ℕ)(D:DAG (Edge N⊕W) g),
    D.Decomp→(hardCorrect root copy D ∨ softCorrect root copy D)→2^(N/8)≤g:=by
  filter_upwards [room,eventually_ge_atTop 4] with N capacity large
  intro K root copy W _ g D hd correct
  have pos:0<g:=Nat.zero_lt_of_lt D.root.isLt
  have h1:N*(N-1)+1≤(N+1)^2:=by have :=Nat.mul_le_mul_left N (Nat.sub_le N 1);nlinarith
  have h2:g+1≤2*g:=by omega
  have dom:16*(N*(N-1)+1)*(g+1)*(N+1)^2≤overhead N*g:=by
    calc
      _≤16*(N+1)^2*(2*g)*(N+1)^2:=by gcongr
      _≤overhead N*g:=by dsimp [overhead];nlinarith only [Nat.zero_le ((N+1)^4*g)]
  have price:2^(N/3-1)≤overhead N*g:=by
    rcases correct with hard|soft
    · have embed:8*(N*(N-1)+1)*(g+1)≤16*(N*(N-1)+1)*(g+1)*(N+1)^2:=by
        have one:1≤(N+1)^2:=Nat.one_le_pow _ _ (by omega)
        have step:=Nat.mul_le_mul_left (16*(N*(N-1)+1)*(g+1)) one
        rw [Nat.mul_one] at step
        exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide:8≤16))).trans step
      exact (hard_price large root copy D hd hard).trans (embed.trans dom)
    · exact (decision_price large root copy D hd soft).trans dom
  exact Nat.le_of_mul_le_mul_left (capacity.trans price) (by dsimp [overhead];positivity)

#print axioms ordinary
end
end Paper7.PermissionDNNFGrowth
