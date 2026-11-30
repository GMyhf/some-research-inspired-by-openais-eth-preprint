import Paper7.DenseBinaryContrast
import Paper7.DenseGridStandardColors

/-! The Euclidean slot price for the stricter E4 tests, on the actual
2^w-color alphabet. At the stated joint precision their one/two directions
are the literal canonical positive binary-port products. -/
noncomputable section
namespace Paper7.DenseGridPrice
open Filter BalancedFactors BalancedFactors.Square EuclideanCuts Grid Checkerboard ProductContraction DenseBinaryContrast
open scoped Topology

theorem true_binary : ∀ᶠ w : ℕ in atTop,
    let q:=ordinaryColors w
    let n:=side (logDim q)-2+1
    let g:=graph n
    ∀(hw : 1≤w) (_system : Prices (Edge n) (ZMod 2) (EuclideanGaussian.premium (Edge n))) (b p : ℕ)
      (_hb : 0<b) (_hp : max (b*(n+1)^2+1) (b+4*w+1)≤p)
      (t : RationalCircuit.Trace (RawPair g.left g.right (Bool⊕Fin q)) ℤ),
      Runs (bits w hw) g.left g.right p b t → rate (logDim q)/128 ≤ logDim (t.length+1) := by
  filter_upwards [grows.eventually charged_tensor_rate] with w price
  let q:=ordinaryColors w;let n:=side (logDim q)-2+1;let g:=graph n
  dsimp only
  intro hw sys b p hb hp t run_
  apply price sys t
  apply coefficients (bits w hw) g.left g.right b p hb _ (left_live (Nat.zero_lt_succ _)) (right_live (Nat.zero_lt_succ _)) t run_
  rw [Checkerboard.sides];exact (Nat.le_max_left _ _).trans hp

theorem canonical_directions (w n b p : ℕ) (hw : 1≤w) (hp : b+4*w+1≤p) :
    (∀(v : Left n) (t : Ports (graph n).left v→Bool⊕Fin (ordinaryColors w)),
      CreatedFactors.Valid b (BinaryDensity.witness p b (spread (bits w hw) t)) ∧
      ∀x,BinaryDensity.witness p b (spread (bits w hw) t) x≠0) ∧
    (∀(v : Right n) (t : Ports (graph n).right v→Bool⊕Fin (ordinaryColors w)),
      CreatedFactors.Valid b (BinaryDensity.witness p b (spread (bits w hw) t)) ∧
      ∀x,BinaryDensity.witness p b (spread (bits w hw) t) x≠0) := by
  constructor
  · intro v t
    have d:=left_degree v
    have h:=Nat.mul_le_mul_left w d
    have g:=canonical (bits w hw) t p b (by rw [Nat.mul_comm 4] at hp;omega)
    exact ⟨g.1,g.2.1⟩
  · intro v t
    have d:=right_degree v
    have h:=Nat.mul_le_mul_left w d
    have g:=canonical (bits w hw) t p b (by rw [Nat.mul_comm 4] at hp;omega)
    exact ⟨g.1,g.2.1⟩

end Paper7.DenseGridPrice
#print axioms Paper7.DenseGridPrice.true_binary
#print axioms Paper7.DenseGridPrice.canonical_directions
