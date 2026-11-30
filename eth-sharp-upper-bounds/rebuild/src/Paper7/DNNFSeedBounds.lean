import Paper7.DNNFExpansion
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Counting a common cut-independent seed distribution. All probabilities
are cleared to integer inequalities, including gates' final lower bound. -/

namespace Paper7.DNNF

open scoped BigOperators

variable {V : Type} [DecidableEq V] [Fintype V]

def localWord (K : V → Finset V) (x : V → Bool) (b : V) : K b → Bool := fun i => x i.val

/-- Store each event seed by its remaining free bits and every block word
excluding the specified bad pattern. This is an actual injection. -/
theorem patterns_count (B : Finset V) (K : V → Finset V) (bad : (v : V) → K v → Bool)
    (H : Finset (V → Bool)) (avoid : ∀ x∈H, ∀ b∈B, localWord K x b ≠ bad b) :
    H.card ≤ 2^(B.biUnion K)ᶜ.card * ∏ b∈B, (2^(K b).card-1) := by
  classical
  let rest := (B.biUnion K)ᶜ
  let T (b : B) := {u : K b.val → Bool // u≠bad b.val}
  let enc (q : H) : (rest → Bool) × ((b : B) → T b) :=
    ⟨fun j => q.val j.val,fun b => ⟨localWord K q.val b.val,avoid _ q.property _ b.property⟩⟩
  have inj : Function.Injective enc := by
    intro x y eq
    apply Subtype.ext
    funext v
    by_cases h : v∈B.biUnion K
    · obtain ⟨b,hb,hv⟩ := Finset.mem_biUnion.mp h
      let u : B := ⟨b,hb⟩
      exact congrArg (fun r : (rest → Bool) × ((b : B) → T b) => (r.2 u).val ⟨v,hv⟩) eq
    · exact congrArg (fun r : (rest → Bool) × ((b : B) → T b) => r.1 ⟨v,Finset.mem_compl.mpr h⟩) eq
  have hcard (b : B) : Fintype.card (T b)=2^(K b.val).card-1 := by
    dsimp [T]
    rw [Fintype.card_subtype_compl]
    simp
  have h := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_pi,hcard] at h
  rw [Finset.prod_coe_sort B (fun v => 2^(K v).card-1)] at h
  exact h

theorem patterns_density (B : Finset V) (K : V → Finset V) (bad : (v : V) → K v → Bool)
    (H : Finset (V → Bool)) (avoid : ∀ x∈H, ∀ b∈B, localWord K x b ≠ bad b)
    (dis : B.toSet.PairwiseDisjoint K) (d : ℕ) (size : ∀ b∈B, (K b).card≤d) :
    H.card*(2^d)^B.card ≤ 2^(Fintype.card V)*(2^d-1)^B.card := by
  classical
  let t := 2^d
  let z (b : V) := 2^(K b).card
  have small (b) (hb : b∈B) : (z b-1)*t ≤ z b*(t-1) := by
    have hzt : z b ≤ t := Nat.pow_le_pow_right (by decide) (size b hb)
    rw [Nat.sub_mul,Nat.mul_sub,one_mul,mul_one]
    exact Nat.sub_le_sub_left hzt _
  have hprod : (∏ b∈B, (z b-1))*t^B.card ≤ (∏ b∈B, z b)*(t-1)^B.card := by
    simpa only [Finset.prod_mul_distrib,Finset.prod_const] using (Finset.prod_le_prod' small)
  have total : 2^(B.biUnion K)ᶜ.card * (∏ b∈B, z b) = 2^(Fintype.card V) := by
    dsimp [z]
    rw [Finset.prod_pow_eq_pow_sum,← Finset.card_biUnion dis,← pow_add,Finset.card_compl_add_card]
  calc
    _ ≤ (2^(B.biUnion K)ᶜ.card * (∏ b∈B, (z b-1)))*t^B.card :=
      Nat.mul_le_mul_right _ (patterns_count B K bad H avoid)
    _ ≤ 2^(B.biUnion K)ᶜ.card * ((∏ b∈B, z b)*(t-1)^B.card) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ hprod
    _ = _ := by rw [← mul_assoc,total]

def Graph.bad (G : Graph V) (v : V) : G.closed v → Bool := fun i => decide (i.val=v)

/-- The zero vertices are exactly the isolated seeds. -/
def Graph.seed (G : Graph V) (q : V → Bool) (v : V) : Bool := decide (localWord G.closed q v ≠ G.bad v)

omit [Fintype V] in
theorem Graph.seed_pos (G : Graph V) (q : V → Bool) : G.pos (G.seed q) := by
  intro a b e
  by_contra! h
  change ¬ decide _ = true ∧ ¬ decide _ = true at h
  simp only [decide_eq_true_eq,not_not] at h
  have ha := congrFun h.1 ⟨b,Finset.mem_insert_of_mem e⟩
  have hb := congrFun h.2 ⟨b,Finset.mem_insert_self _ _⟩
  have ne : b≠a := fun he => G.loopless a (he ▸ e)
  simp [localWord,Graph.bad,ne] at ha hb
  exact Bool.noConfusion (hb.symm.trans ha)

noncomputable def Graph.seedsIn (G : Graph V) (R : (V → Bool) → Prop) : Finset (V → Bool) := by
  classical
  exact Finset.univ.filter fun q => R (G.seed q)

theorem Graph.rectangle_density (G : Graph V) {S : Finset V} {R : (V → Bool) → Prop}
    (hr : Rectangle S R) (hs : ∀ x, R x → G.pos x) (Δ : ℕ) (hd : ∀ a, (G.adj a).card ≤ Δ) :
    ∃ m, (G.cross S).card ≤ m*(1+Δ^2)*Δ ∧
      (G.seedsIn R).card*(2^(Δ+1))^m ≤ 2^(Fintype.card V)*(2^(Δ+1)-1)^m := by
  obtain ⟨B,hf,hdis,hsize⟩ := G.packing Δ hd (forced R)
  refine ⟨B.card,(G.cross_le_forced hr hs Δ hd).trans (Nat.mul_le_mul_right _ hsize),?_⟩
  classical
  apply patterns_density B G.closed G.bad _ _ hdis _ (fun b _ => G.closed_card Δ hd b)
  intro q hq b hb
  have hR : R (G.seed q) := (Finset.mem_filter.mp hq).2
  simpa only [Graph.seed, decide_eq_true_eq] using mem_forced.mp (hf hb) _ hR

theorem weaken_density {c N t m k : ℕ} (ht : 0<t) (h : c*t^m ≤ N*(t-1)^m) (hkm : k≤m) :
    c*t^k ≤ N*(t-1)^k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [pow_add,pow_add,← mul_assoc,← mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right (h.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.sub_le _ _) _))) (Nat.pow_pos ht)

end Paper7.DNNF

#print axioms Paper7.DNNF.patterns_density
#print axioms Paper7.DNNF.Graph.seed_pos
#print axioms Paper7.DNNF.Graph.rectangle_density
