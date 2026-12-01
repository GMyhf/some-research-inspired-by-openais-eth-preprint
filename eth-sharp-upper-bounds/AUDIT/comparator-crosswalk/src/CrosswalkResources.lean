import VisitedTrimFixture24

namespace SharpETH.Crosswalk
open OAI.Algorithms.SubexponentialSAT.Computation
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace

/-- An official located trace with radius W has a visited-cell bound independent
of its duration; the input tape's initial footprint is counted separately. -/
theorem space_of_prefix_radius (M : PrimitiveMachine) (x : List Bool)
    (T W : Nat)
    (h : ∀ (u : Nat) (c : LocatedCfg M), u ≤ T →
      Trace (locatedStep M) u (locatedInit M x) c →
      ∀ i, -(W : Int) ≤ c.position i ∧ c.position i ≤ (W : Int)) :
    ∀ (u : Nat) (c : LocatedCfg M), u ≤ T →
      Trace (locatedStep M) u (locatedInit M x) c →
      visitedSpace c ≤ M.tapeCount * (2 * W + 1) + (x.length - 1) := by
  classical
  intro u c hu hcu
  let lo : Fin M.tapeCount → Int := fun _ => -(W : Int)
  let hi : Fin M.tapeCount → Int := fun i =>
    (W : Int) + if i = M.inputTape then ((x.length - 1 : Nat) : Int) else 0
  have hinit : ∀ i, lo i ≤ (locatedInit M x).lower i ∧
      (locatedInit M x).upper i ≤ hi i := by
    intro i
    simp only [lo, hi, locatedInit, Int.ofNat_eq_natCast]
    split_ifs <;> omega
  have hp : ∀ v d, v ≤ u → Trace (locatedStep M) v (locatedInit M x) d →
      ∀ i, lo i ≤ d.position i ∧ d.position i ≤ hi i := by
    intro v d hv hd i
    obtain ⟨hl, hr⟩ := h v d (hv.trans hu) hd i
    simp only [lo, hi]
    split_ifs <;> omega
  have hsum := visitedSpace_le_of_envelope c lo hi
    (locatedTrace_envelope hcu lo hi hinit hp)
  have hwidth (i : Fin M.tapeCount) :
      (hi i - lo i + 1).toNat =
        (2 * W + 1) + if i = M.inputTape then x.length - 1 else 0 := by
    simp only [lo, hi]
    split_ifs <;> omega
  simpa only [hwidth, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Nat.nsmul_eq_mul, Nat.mul_add, Finset.sum_ite_eq', Finset.mem_univ, if_true] using hsum

#print axioms space_of_prefix_radius
end SharpETH.Crosswalk
