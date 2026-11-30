import Paper7.GlobalEdgeTensor
import Paper7.GlobalEdgeRectangles
import Paper7.GlobalEdgeHardPins
import Paper7.AlgebraEuclideanPrice

/-! Join the actual scalar state sum to the unchanged Euclidean price
format. The external Prices parameter is explicit; no numerical verifier
is assumed to output this formal tensor. The positive-cover result does
not apply to signed cancellation. -/
namespace Paper7.GlobalEdge
open scoped BigOperators
open EuclideanCuts
variable {V E K : Type} [Fintype V] [Fintype E] [DecidableEq E] [Field K]

noncomputable def coefficients (p : E → Bool → V) (q : ℕ) : Tensor (fun _ : E => q) K :=
  fun x => MvPolynomial.coeff (word p q (locals p q x)) (stateSum p q)

omit [DecidableEq E] in
theorem coefficients_equal (p : E → Bool → V) (q : ℕ) :
    coefficients (K:=K) p q=wireTensor (fun _ : E => q) := independent_wires p q

theorem exact_external_price {δ : ℝ} (P : Prices E K δ) (p : E → Bool → V)
    (q : ℕ) (hq : 1≤q) :
    P.value (fun _ : E => q) (coefficients p q)=
      (2:ℝ)^((2*(∑_e : E,logDim q))/δ) := by
  rw [coefficients_equal]
  exact P.wires _ (fun _ => hq)

theorem original_price_bound {J : Type} [Fintype J] {δ : ℝ} (P : Prices E K δ)
    (positive : 0<δ) (p : E → Bool → V) (q : ℕ) (hq : 1≤q)
    (mass : 0<∑_e : E,logDim q) (cuts : J → V → Bool) (rank : J → ℕ)
    (ranks : ∀j,1≤rank j)
    (represents : Border (sumClass p (fun _ : E => q) cuts rank) (coefficients (K:=K) p q)) :
    1≤∑j,deficit (magnitude p (cuts j) (fun _ : E => logDim q)) (logDim (rank j))
      (∑_e : E,logDim q) δ := by
  rw [coefficients_equal] at represents
  exact wire_inequality P positive p (fun _ => q) (fun _ => hq) mass cuts rank ranks represents

theorem original_rank_bound {δ : ℝ} (P : Prices E K δ) (hd : 0<δ)
    (p : E → Bool → V) (r : V) (connected : ∀v,Relation.ReflTransGen (Adj p) r v)
    (A : Finset (V → Bool)) (q R b : ℕ) (hq : 2≤q) (hR : 1≤R)
    (hm : 0<Fintype.card E) (hb : 0<b) (balanced : ∀c∈A,b≤(boundary p c).card)
    (scale : 4*(Fintype.card E:ℝ)*δ*Real.logb 2 (8*Real.exp 1*Fintype.card E/b)≤logDim q)
    (represents : Border (sumClass p (fun _ : E => q) (fun c : A => c.val) (fun _ => R))
      (coefficients (K:=K) p q)) : logDim q*Real.sqrt b/2<logDim R := by
  rw [coefficients_equal] at represents
  exact connected_wire_rank P hd p r connected A q R b hq hR hm hb balanced scale represents

#print axioms exact_external_price
#print axioms original_price_bound
#print axioms original_rank_bound
end Paper7.GlobalEdge
