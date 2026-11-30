import Paper7.DNNFSeedBounds
import Paper7.DNNFProjection
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A precise exponential lower bound for shared bounded-fan-in DNNFs with
existential auxiliaries. The only graph-family input is an explicit balanced
edge-expansion inequality. -/

namespace Paper7.DNNF

open scoped BigOperators

variable {V W : Type} [DecidableEq V] [Fintype V] [DecidableEq W] {g : ℕ}

theorem Graph.cover_lower (G : Graph V) (D : DAG V g) (hD : D.Decomp)
    (computes : ∀ x, D.sem x D.root ↔ G.pos x) (hn : 2≤Fintype.card V)
    (Δ : ℕ) (hd : ∀ v, (G.adj v).card ≤ Δ) (hΔ : 0<Δ) (k : ℕ)
    (expands : ∀ S, Balanced (Fintype.card V) S → k*(1+Δ^2)*Δ ≤ (G.cross S).card) :
    (2^(Δ+1))^k ≤ (3*g+1)*(2^(Δ+1)-1)^k := by
  classical
  obtain ⟨C,cut,R,hcount,cert,cover⟩ := balanced_rectangle_cover D hD hn
  let t := 2^(Δ+1)
  let N := 2^(Fintype.card V)
  have ht : 0<t := Nat.pow_pos (by decide)
  have total : (Finset.univ : Finset (V → Bool)) ⊆ C.biUnion (fun j => G.seedsIn (R j)) := by
    intro q _
    obtain ⟨j,hj,hr⟩ := cover _ ((computes _).2 (G.seed_pos q))
    exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩⟩
  have ct : N ≤ ∑ j∈C, (G.seedsIn (R j)).card := by
    simpa [N] using (Finset.card_le_card total).trans Finset.card_biUnion_le
  have localBound (j) (hj : j∈C) : (G.seedsIn (R j)).card*t^k ≤ N*(t-1)^k := by
    obtain ⟨bal,rect,hs⟩ := cert j hj
    obtain ⟨m,hcross,hm⟩ := G.rectangle_density rect (fun x hx => (computes x).1 (hs x hx)) Δ hd
    apply weaken_density ht hm
    have h := (expands _ bal).trans hcross
    rw [Nat.mul_assoc,Nat.mul_assoc m] at h
    exact Nat.le_of_mul_le_mul_right h (Nat.mul_pos (by omega) hΔ)
  have hmain : N*t^k ≤ N*(C.card*(t-1)^k) := by
    calc
      _ ≤ (∑ j∈C, (G.seedsIn (R j)).card)*t^k := Nat.mul_le_mul_right _ ct
      _ = ∑ j∈C, (G.seedsIn (R j)).card*t^k := Finset.sum_mul _ _ _
      _ ≤ ∑ _j∈C, (N*(t-1)^k) := Finset.sum_le_sum localBound
      _ = _ := by simp; ring
  exact (Nat.le_of_mul_le_mul_left hmain (Nat.pow_pos (by decide))).trans (Nat.mul_le_mul_right _ hcount)

/-- Take reciprocal edge expansion H and degree bound Δ as concrete integers.
The cut threshold grows linearly at every fixed positive Δ and H. -/
theorem Graph.existential_lower (G : Graph V) (D : DAG (V ⊕ W) g) (hD : D.Decomp)
    (computes : ∀ x, (∃ y : W→Bool, D.sem (Sum.elim x y) D.root) ↔ G.pos x)
    (hn : 2≤Fintype.card V) (Δ H : ℕ) (hΔ : 0<Δ) (hH : 0<H)
    (hd : ∀ v, (G.adj v).card ≤ Δ)
    (expands : ∀ S, Balanced (Fintype.card V) S → Fintype.card V ≤ H*(G.cross S).card) :
    let k := Fintype.card V/(H*((1+Δ^2)*Δ))
    (2^(Δ+1))^k ≤ (3*g+1)*(2^(Δ+1)-1)^k := by
  dsimp only
  apply G.cover_lower D.project (D.project_decomp hD) (fun x => (D.project_sem hD D.root x).trans (computes x))
    hn Δ hd hΔ
  intro S hS
  apply Nat.le_of_mul_le_mul_left (c := H) _ hH
  calc
    H*(Fintype.card V/(H*((1+Δ^2)*Δ))*(1+Δ^2)*Δ) =
        Fintype.card V/(H*((1+Δ^2)*Δ))*(H*((1+Δ^2)*Δ)) := by ring
    _ ≤ Fintype.card V := Nat.div_mul_le_self _ _
    _ ≤ _ := expands _ hS

/-- The exponential base is explicit and strictly larger than one. -/
theorem Graph.existential_exponential (G : Graph V) (D : DAG (V ⊕ W) g) (hD : D.Decomp)
    (computes : ∀ x, (∃ y : W→Bool, D.sem (Sum.elim x y) D.root) ↔ G.pos x)
    (hn : 2≤Fintype.card V) (Δ H : ℕ) (hΔ : 0<Δ) (hH : 0<H)
    (hd : ∀ v, (G.adj v).card ≤ Δ)
    (expands : ∀ S, Balanced (Fintype.card V) S → Fintype.card V ≤ H*(G.cross S).card) :
    let t : ℝ := 2^(Δ+1)
    let k := Fintype.card V/(H*((1+Δ^2)*Δ))
    1 < t/(t-1) ∧ (t/(t-1))^k ≤ 3*(g:ℝ)+1 := by
  dsimp only
  have ht : 1 < (2:ℝ)^(Δ+1) := one_lt_pow₀ (by norm_num) (by omega)
  have hnat := G.existential_lower D hD computes hn Δ H hΔ hH hd expands
  have hp : 1 ≤ (2:ℕ)^(Δ+1) := Nat.one_le_pow _ _ (by decide)
  constructor
  · apply (one_lt_div (by linarith)).2
    linarith
  · rw [div_pow,div_le_iff₀ (pow_pos (sub_pos.mpr ht) _)]
    have hu := Nat.cast_le (α := ℝ) |>.mpr hnat
    push_cast [Nat.cast_sub hp] at hu
    exact hu

end Paper7.DNNF

#print axioms Paper7.DNNF.Graph.cover_lower
#print axioms Paper7.DNNF.Graph.existential_lower
#print axioms Paper7.DNNF.Graph.existential_exponential
