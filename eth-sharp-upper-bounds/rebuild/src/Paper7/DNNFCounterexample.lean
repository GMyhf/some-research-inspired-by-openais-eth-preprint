import Paper7.DNNFExpanderExistence
import Paper7.DNNFPinnedFormula
import Mathlib.Analysis.SpecificLimits.Normed

/-! A single nonuniform ordinary CNF family, independent of all later circuit
and polynomial parameters. Its central NAND size is linear and every
existential shared DNNF for its true output is exponentially large. -/

namespace Paper7.DNNF.Counterexample

open Filter
open Paper7.SharedCircuit

def scale : ℕ := 12*((1+64^2)*64)
def n (m : ℕ) := 4*(scale*m)
def linear : ℕ := 7*(4*scale*64)+1
noncomputable def base : ℝ := 2^65/(2^65-1)

theorem scale_pos : 0<scale := by decide
theorem base_gt : 1<base := by norm_num [base]

noncomputable def family (m : ℕ) (hm : 0<m) : Graph (Fin (n m)) :=
  (Permutations.expander_exists (scale*m) (Nat.mul_pos scale_pos hm)).choose

theorem degree (m : ℕ) (hm : 0<m) : ∀ v, ((family m hm).adj v).card≤64 :=
  (Permutations.expander_exists (scale*m) (Nat.mul_pos scale_pos hm)).choose_spec.1

theorem expands (m : ℕ) (hm : 0<m) :
    ∀ S, Balanced (n m) S → n m≤12*((family m hm).cross S).card :=
  (Permutations.expander_exists (scale*m) (Nat.mul_pos scale_pos hm)).choose_spec.2

noncomputable def formula (m : ℕ) (hm : 0<m) (x : Fin (n m)→Bool) := PinnedCNF.formula (family m hm).edges x

theorem formula_count (m : ℕ) (hm : 0<m) (x : Fin (n m)→Bool) :
    PinnedCNF.modelCount (formula m hm x)=1 ↔ (family m hm).pos x := by
  classical
  rw [formula,Graph.pinned_count]
  split <;> simp_all

theorem formula_size (m : ℕ) (hm : 0<m) (x : Fin (n m)→Bool) :
    (formula m hm x).length ≤ 65*n m := by
  have h := (family m hm).pinned_clause_count 64 (degree m hm) x
  simp only [Fintype.card_fin] at h
  exact h.trans (by omega)

theorem central (m : ℕ) (hm : 0<m) :
    ∃ (s : ℕ) (P : Program (BoolGate (Fin (n m))) s) (out : Fin s), s≤linear*m ∧
      ∀ x, P.run (BoolGate.interpret x) out=true ↔ PinnedCNF.modelCount (formula m hm x)=1 := by
  obtain ⟨s,P,out,hs,he⟩ := (family m hm).central_circuit 64 (degree m hm)
  refine ⟨s,P,out,hs.trans ?_,fun x => (he x).trans (formula_count m hm x).symm⟩
  simp only [Fintype.card_fin,linear,n]
  nlinarith

theorem exponential {W : Type} [DecidableEq W] (m : ℕ) (hm : 0<m) {g : ℕ}
    (D : DAG (Fin (n m) ⊕ W) g) (hd : D.Decomp)
    (correct : ∀ x, (∃ y, D.sem (Sum.elim x y) D.root) ↔ PinnedCNF.modelCount (formula m hm x)=1) :
    base^m ≤ 3*(g:ℝ)+1 := by
  have hn : 2 ≤ Fintype.card (Fin (n m)) := by
    rw [Fintype.card_fin]
    unfold n
    have := Nat.mul_pos scale_pos hm
    omega
  have h := ((family m hm).existential_exponential D hd (fun x => (correct x).trans (formula_count m hm x))
    hn 64 12 (by decide) (by decide) (degree m hm) (by simpa only [Fintype.card_fin] using expands m hm)).2
  have hk : n m/scale=4*m := by
    rw [show n m=(4*m)*scale by unfold n; ring,Nat.mul_div_cancel _ scale_pos]
  change base^(Fintype.card (Fin (n m))/scale)≤_ at h
  rw [Fintype.card_fin,hk] at h
  exact (pow_le_pow_right₀ base_gt.le (by omega : m≤4*m)).trans h

/-- Every polynomial in the central circuit upper bound is eventually
insufficient, even allowing nonuniformity, arbitrary sharing and witnesses. -/
theorem no_polynomial_normalization (C d : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ (hm : 0<m) (W : Type) [DecidableEq W] (g : ℕ)
      (D : DAG (Fin (n m) ⊕ W) g), D.Decomp →
      (∀ x, (∃ y, D.sem (Sum.elim x y) D.root) ↔ PinnedCNF.modelCount (formula m hm x)=1) →
      C*(linear*m)^d<g := by
  let M := 3*C*linear^d+1
  have hM : 0<(M:ℝ) := by dsimp [M]; positivity
  have small := (tendsto_pow_const_div_const_pow_of_one_lt d base_gt).eventually (gt_mem_nhds (one_div_pos.mpr hM))
  filter_upwards [small] with m hs
  intro hm W _ g D hd hc
  by_contra! hcap
  have hp : 0<base^m := pow_pos (lt_trans zero_lt_one base_gt) _
  have strict := (div_lt_div_iff₀ hp hM).mp hs
  have hmd : 1≤m^d := Nat.one_le_pow _ _ hm
  have cap' : 3*g+1≤M*m^d := by
    dsimp [M]
    rw [Nat.add_mul,Nat.one_mul]
    have h := Nat.mul_le_mul_left 3 hcap
    rw [Nat.mul_pow] at h
    nlinarith
  have hreal : 3*(g:ℝ)+1≤(M:ℝ)*(m:ℝ)^d := by exact_mod_cast cap'
  have lower := exponential m hm D hd hc
  nlinarith

end Paper7.DNNF.Counterexample

#print axioms Paper7.DNNF.Counterexample.formula_count
#print axioms Paper7.DNNF.Counterexample.central
#print axioms Paper7.DNNF.Counterexample.exponential
#print axioms Paper7.DNNF.Counterexample.no_polynomial_normalization
