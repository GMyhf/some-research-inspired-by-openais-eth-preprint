import Paper7.DenseGridCheckerboard
import Paper7.RegularPortCertificate
import Paper7.AlgebraLargeGrid

/-! The actual common unit trace on the grid tests forces the Euclidean
independent-edge price. The proof pays for the raw table substitutions
and absorbs them into the explicit asymptotic lower bound. -/
noncomputable section
namespace Paper7.DenseGridPrice
open BalancedFactors BalancedFactors.Square EuclideanCuts TreeDescent Grid ProductContraction MvPolynomial
open Checkerboard Filter
open scoped Topology

private theorem binary {V E L U : Type} {p : E→Bool→V} {q : ℕ} (g : Coloring p L U)
    {K : Type} [Field K] (d : ℕ) (c : Circuit K (RawPair g.left g.right (Fin q)) Unit) :
    coefficients d (rename g.emb (c.evalMap C X ())) ∈ binaryOutputs (SlotVar p (fun _ => q)) K d c.gates := by
  let φ := (rename (g.emb (q:=q)) : MvPolynomial _ K →ₐ[K] MvPolynomial _ K).toRingHom
  have mapc : φ.comp C = C := by ext k;simp [φ]
  have vars : φ ∘ X = fun j => X (g.emb j) := by funext j;simp [φ]
  have he := RegularPortCertificate.map_evaluation C φ c X ()
  rw [mapc,vars] at he
  change coefficients d (φ (c.evalMap C X ())) ∈ _
  rw [←he]
  exact BinaryCircuit.output c _ (fun j => le_of_eq (totalDegree_X ..)) () d

private theorem side_le {q : ℕ} (hq : 2≤q) (hw : 1≤logDim q) : side (logDim q)-2+1≤q-1 := by
  let w := logDim q
  have hwq : w≤q := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by positivity : (0:ℝ)<q)).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n:=q)).le
  have hL : 1≤logarithm w := by
    have H := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2)
      (by change 2≤2+logDim q; linarith : 2≤2+w)
    simpa [logarithm] using H
  have hD : 1≤divisor w := Real.one_le_rpow hL (by norm_num)
  have ht : 0≤tentative w := div_nonneg (Real.sqrt_nonneg _) (by change 0≤16*divisor w; linarith)
  have hs : (side w:ℝ)≤w := calc
    _ ≤ tentative w := Nat.floor_le ht
    _ ≤ Real.sqrt w := div_le_self (Real.sqrt_nonneg _) (show 1≤16*divisor w by linarith)
    _ ≤ w := (Real.sqrt_le_iff.mpr ⟨by dsimp [w]; linarith,by change 1≤w at hw; nlinarith [sq_nonneg (w-1)]⟩)
  have hi : side w≤q := by exact_mod_cast hs.trans hwq
  change side w-2+1≤q-1;omega

private theorem absorb {q N T gates : ℕ} (hq : 2≤q) (hN : N≤q) (cost : gates ≤ N^2*(q^4+1)+8*T+2) :
    logDim (gates+1) ≤ logDim (T+1)+10*logDim q := by
  have q4 : 16≤q^4 := Nat.pow_le_pow_left hq 4
  have q6 : 1≤q^6 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have h : gates+1 ≤ (T+1)*q^10 := calc
    _ ≤ q^2*(q^4+1)+8*T+3 := by
        have e := Nat.mul_le_mul_right (q^4+1) (Nat.pow_le_pow_left hN 2);omega
    _ ≤ q^2*(2*q^4)+8*T+3 := by gcongr;omega
    _ = 2*q^6+8*T+3 := by ring
    _ ≤ (T+1)*(16*q^6) := by nlinarith only [q6,Nat.mul_le_mul_left T q6]
    _ ≤ (T+1)*(q^4*q^6) := by gcongr
    _ = _ := by ring
  have h' : ((gates+1:ℕ):ℝ) ≤ ((T+1:ℕ):ℝ) * (q:ℝ)^10 := by exact_mod_cast h
  have log := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (show (0:ℝ)<(gates+1:ℕ) by positivity) h'
  rw [Real.logb_mul (by positivity : ((T+1:ℕ):ℝ)≠0) (by positivity : (q:ℝ)^10≠0),Real.logb_pow] at log
  simpa only [logDim,Nat.cast_ofNat] using log

theorem charged_tensor_rate : ∀ᶠ q : ℕ in atTop,
    let w := logDim q
    let n := side w-2+1
    let g := graph n
    ∀ (_system : Prices (Edge n) (ZMod 2) (EuclideanGaussian.premium (Edge n))) (t : RationalCircuit.Trace (RawPair g.left g.right (Bool ⊕ Fin q)) ℤ),
      (∀(ρ : ∀v,Ports g.left v→Fin q) (σ : ∀v,Ports g.right v→Fin q),
        coeff ((allBlocks _).embDomain (chosen g.left g.right ρ σ)) ((extractCircuit g.left g.right t).evalMap C X ())=
          if assignment g.left ρ=assignment g.right σ then 1 else 0) → rate w/128 ≤ logDim (t.length+1) := by
  have ht : Tendsto logDim atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [slot_grid_rate (ZMod 2),ht.eventually (rate_dominates 1280 (by norm_num)),
    ht.eventually_ge_atTop 1,eventually_ge_atTop 2] with q lower dom hw hq
  let w := logDim q
  let n := side w-2+1
  let g := graph n
  dsimp only
  intro system t ok
  have hn : 0<n := Nat.zero_lt_succ _
  let c := extractCircuit g.left g.right t
  let P := c.evalMap C X ()
  let d := Fintype.card (Vertex n)
  have eq_ := g.tensor P ok
  have exact_ := binary g d c
  have price := lower c.gates system _ eq_ (fun f vanish => vanish _ exact_)
  have lim := side_le hq hw
  have Nle : n+1≤q := by change side (logDim q)-2+1+1≤q;omega
  have cost := extractCircuit_cost g.left g.right t
  have extra := lift_size n q (by omega)
  change liftWork g.left (Fin q) + liftWork g.right (Fin q) ≤ _ at extra
  have total : c.gates ≤ (n+1)^2*(q^4+1)+8*t.length+2 := by change c.gates≤_ at cost;omega
  have charge := absorb hq Nle total
  change rate w / 64 ≤ logDim (c.gates+1) at price
  change (1280:ℝ)*w ≤ rate w at dom
  change logDim (c.gates+1)≤logDim (t.length+1)+10*w at charge
  change rate w/128≤_;linarith

theorem trace_rate : ∀ᶠ q : ℕ in atTop,
    let w := logDim q
    let n := side w-2+1
    let g := graph n
    ∀ (_system : Prices (Edge n) (ZMod 2) (EuclideanGaussian.premium (Edge n))) (b p : ℕ)
      (_hb : 0<b) (_hp : b*(n+1)^2+1≤p)
      (t : RationalCircuit.Trace (RawPair g.left g.right (Bool ⊕ Fin q)) ℤ),
      DenseRuns g.left g.right p b t → rate w/128 ≤ logDim (t.length+1) := by
  filter_upwards [charged_tensor_rate] with q price
  let n:=side (logDim q)-2+1
  let g:=graph n
  dsimp only
  intro system b p hb hp t ok
  exact price system t (extracted_coefficients g.left g.right b p hb (by rw [Checkerboard.sides];exact hp)
    (left_live (Nat.zero_lt_succ _)) (right_live (Nat.zero_lt_succ _)) t ok)

end Paper7.DenseGridPrice
#print axioms Paper7.DenseGridPrice.trace_rate
