import Paper7.AlgebraPermissionMixedBlocks
import Paper7.AlgebraTwoReadouts

/-! The nonlinear mixed-coordinate source inequality for one fixed physical
CNF. Public shifts, arbitrary joint exact-field responses and genuinely modular
words can coexist, including rational public rows of negative valuation. -/

namespace Paper7.PermissionMixedPrice

open Finset CopyCuts PermissionMixedBlocks WordRestriction SwitchRank AnalysisSplit
open Filter TwoPrinted TwoLayouts RouteBias
open scoped Classical BigOperators Topology

variable {N K k u : ℕ} {Q J A : Type} [Fintype J] {C : Q → Port N K → Bool}
  (B : J → Item C) (m : Q→ℕ)

noncomputable def total := ∑ j, (B j).capacity * (1/(2:ℚ)^m (B j).cut)

noncomputable def terms (i : (j : J) × (B j).Index) := (B i.1).terms i.2

theorem price :
    (∑ i : (j : J) × (B j).Index, 1 / (2:ℚ)^m (terms B i).atCut) ≤ total B m := by
  rw [Fintype.sum_sigma]
  apply sum_le_sum
  intro j _
  simp only [terms,Item.atCut,sum_const,card_univ,nsmul_eq_mul]
  gcongr
  exact_mod_cast Item.size (B j)

variable [DecidableEq A] [Fintype Q] [DecidableEq Q] [Nonempty Q]
  (s : Source N k K u A) (δ : Fin k→Bool) (width : ∀ q, m q ≤ k)
  (good : ∀ q, (m q : ℚ) ≤ |BangCore.dot (vec (SixFactors.owner s C false) (SixFactors.owner s C true) q)
     (BangCore.bitSign ∘ δ)|) (root : Fin N) (large : 2 ≤ N)
  (out : (Port N K→Bool)→ℤ)

include width good large in
omit [DecidableEq A] [Fintype Q] [DecidableEq Q] [Nonempty Q] in
theorem cumulative
    (acceptable : ∀ x, ∃ e : ℤ, ∑ j, (B j).raw x = (out x : ℚ) + 2*e) :
    ((∀ x, (out x : ZMod 2) = (countCNF root x : ZMod 2)) → 1 ≤ total B m) ∧
    ((∀ x, countCNF root x ≤ 1 → (out x : ZMod 2) = (countCNF root x : ZMod 2)) →
      (k.choose (k/2) : ℚ)/2^k ≤ total B m) := by
  choose err eq using acceptable
  let out' (x : Port N K→Bool) : ℤ := out x + 2 * err x
  let φ := Int.castRingHom ℚ
  let ψ := Int.castRingHom (ZMod 2)
  have inj : Function.Injective φ := Int.cast_injective
  have two : (2 : ZMod 2) = 0 := by decide
  have actual (x) : φ (out' x) = ∑ i, work C (terms B i) x := by
    rw [Fintype.sum_sigma]
    simpa [φ,out',Item.raw,terms] using (eq x).symm
  have residue (x) : ψ (out' x) = (out x : ZMod 2) := by simp [out',ψ,two]
  have w (i : (j : J) × (B j).Index) := width (terms B i).atCut
  constructor
  · intro exactBit
    exact (TwoPrices.rank_one k _ w (SixFactors.count s δ m good root large φ ψ inj out'
      (terms B) actual two (fun x => (residue x).trans (exactBit x)))).trans (price B m)
  · intro promise
    exact (TwoPrices.normalize _ k _ w (SixFactors.decision s δ m good root large φ ψ inj out'
      (terms B) actual (fun x h => (residue x).trans (promise x h)))).trans (price B m)

omit [DecidableEq A] [Fintype Q] [DecidableEq Q] [Nonempty Q] in
theorem transfer (valid : ∀ j, (B j).valid)
    (row : ∀ x, (out x : ℚ) = ∑ j, (B j).actual x) (x : Port N K→Bool) :
    ∃ e : ℤ, ∑ j, (B j).raw x = (out x : ℚ) + 2*e := by
  choose e h using fun j => Item.correction (B j) (valid j) x
  refine ⟨∑ j, e j,?_⟩
  simp only [h,sum_add_distrib,←mul_sum,Int.cast_sum,row]

variable {u' v : ℕ} [Fintype A] [Nonempty A] (root' : Fin N) (seed : Pins N → Bool)
  (g : Layouts u' v A root' seed)

local instance (N : ℕ) : Nonempty (Fin (PhysicalCells.printedK N)) :=
  Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies N)

theorem original (many : 22 ≤ Fintype.card A) : ∀ᶠ N : ℕ in atTop,
    ∀ (u' v : ℕ) (root' : Fin N) (seed : Pins N → Bool) (g : Layouts u' v A root' seed),
      MainLoad g → ∀ Δ, 2 * (cellCount v)^2 * Δ ≤ wires root' seed → Collision g Δ →
      ∃ z : Choice (TwoPrinted.fit N) (mainOwner g) (appendixOwner g) (gap N),
        (∀ q : Coordinates u' v, N ≤ 30720000 * gap N q * (RouteBias.width q).sqrt) ∧
        (∀ signs, models root' (assignment (SixPorts.source (TwoPrinted.fit N) z.labels z.copies) signs) =
          ∏ i, ((signs i false).toNat + (signs i true).toNat)) ∧
        ∀ (B : J → Item (TwoReadouts.cuts g z)) (out : (Ports N → Bool) → ℤ),
          (∀ x, ∃ e : ℤ, ∑ j, (B j).raw x = (out x : ℚ) + 2*e) →
          (((∀ x, (out x : ZMod 2) = (models root' x : ZMod 2)) → 1 ≤ total B (gap N)) ∧
          ((∀ x, models root' x ≤ 1 → (out x : ZMod 2) = (models root' x : ZMod 2)) →
            ((N/6).choose ((N/6)/2) : ℚ)/2^(N/6) ≤ total B (gap N))) := by
  filter_upwards [PrintedWidths.eventual] with N ready
  intro u' v root' seed g main Δ room collision
  obtain ⟨⟨z⟩,margins⟩ := TwoPrinted.source g ready main many Δ room collision
  have large : 2 ≤ N := by have := ready.2.1; omega
  refine ⟨z,margins,TwoPrinted.restricted_models g z large,fun B out h => ?_⟩
  exact cumulative B (gap N) (SixPorts.source (TwoPrinted.fit N) z.labels z.copies)
    (fun i => (z.copies i).2) (fun _ => Nat.div_le_self ..) z.margin root' large out h

#print axioms cumulative
#print axioms transfer
#print axioms original

end Paper7.PermissionMixedPrice
