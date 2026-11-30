import NativeModeABI
import PhysicalModeDegree
import PhysicalWireSharpBudget
import GeneralNativeSharpRate

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeDfsActive
open NativeDfsActive.History (maximum peak lower)
open Menu (Base Slot indices sAt wirePairs left right physical_group_degree physical_wires_at_density)
open scoped BigOperators

private theorem fin_fibre_filter_length {A : Type} [DecidableEq A]
    {N : Nat} (f : Fin N → A) (g : A) :
    Fintype.card {i : Fin N // f i = g} =
      ((List.finRange N).filter (fun i => decide (f i = g))).length := by
  let l := (List.finRange N).filter (fun i => decide (f i = g))
  have h : l.toFinset = (Finset.univ : Finset (Fin N)).filter (fun i => f i = g) := by
    ext i
    simp [l]
  rw [Fintype.card_subtype, ← h, List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]

/-- Compact wire degree is charged at the occurrence level, retaining
parallel wires, and is bounded by the measured original group width. -/
theorem actual_group_degree_le_width (a : Environment) (side : Bool) (g : Fin a.m.a.J)
    (x : Menu.Wires a.m.a a.m.d → Bool) :
    Fintype.card {i : Fin a.graph.E // endpoint side ((wirePairs a.m.a a.m.d).get i) = g}
      ≤ (a.m.group side g x).totalWidth := by
  rw [fin_fibre_filter_length, group_total_width, total_original_slots]
  change (((List.finRange (wirePairs a.m.a a.m.d).length).filter
      ((fun q : Slot a.m.a => decide (endpoint side q = g)) ∘ (wirePairs a.m.a a.m.d).get)).length)
    ≤ ((((indices a.m.a).filter (fun q => decide (endpoint side q = g))).map
        (fun q => (sAt a.m.a a.m.d q).b.Ngh)).sum)
  rw [← List.length_map (f := (wirePairs a.m.a a.m.d).get), ← List.filter_map,
    List.finRange_map_get]
  exact physical_group_degree a.m.a a.m.d (endpoint side) g

/-- Both peaks are from the very same graph used by the callback bank. -/
theorem actual_maximum_le_group_width (a : Environment) (D : Nat)
    (cap : ∀ s g, (a.m.group s g (fun _ => false)).totalWidth ≤ D) :
    maximum a.graph ≤ D := by
  change max (peak (left a.m.a a.m.d)) (peak (right a.m.a a.m.d)) ≤ D
  apply max_le
  · unfold peak
    apply Finset.sup_le
    intro g _
    exact (actual_group_degree_le_width a false g (fun _ => false)).trans (cap false g)
  · unfold peak
    apply Finset.sup_le
    intro g _
    exact (actual_group_degree_le_width a true g (fun _ => false)).trans (cap true g)

/-- The actual positive-width mode has a genuinely incident vertex. -/
theorem actual_positive_maximum (a : Environment) (pos : 0 < a.graph.E) :
    0 < maximum a.graph := by
  let i : Fin a.graph.E := ⟨0,pos⟩
  let f : Fin a.graph.E → Fin a.m.a.J := left a.m.a a.m.d
  have h : Nonempty {j : Fin a.graph.E // f j = f i} := ⟨⟨i,rfl⟩⟩
  exact (Fintype.card_pos_iff.mpr h).trans_le
    ((lower f (f i)).trans (Nat.le_max_left _ _))

/-- Replace the abstract edge and degree parameters of the sharp fee by
the actual source incidence totals and measured group widths. The only
remaining numeric premises bound those measured quantities. -/
theorem actual_mode_fee_at_density (a : Environment) {n K A C c : Nat}
    (hn : 20 ≤ n) (hJ : a.m.a.J*a.m.a.J ≤ A*n) (hK : K ≤ C*n)
    (hmode : (∑ q, a.m.d q) ≤ K)
    (hinc : (∑ q, (sAt a.m.a a.m.d q).b.Ngh) ≤ K*(Nat.clog 2 n)^c)
    (hgroup : ∀ s g, (a.m.group s g (fun _ => false)).totalWidth ≤
      Nat.ceil (((n : ℝ)*SharpETH.officialDensity n)^(9/10 : ℝ))) :
    Paper7.CircuitBlocks.fee a.graph.E (max (maximum a.graph)
      (Nat.ceil (((n : ℝ)*SharpETH.officialDensity n)^(9/10 : ℝ)))) ≤
      (2*((A+C*(c+3)+2 : Nat) : ℝ)*Real.sqrt 10)*SharpETH.generalScale n := by
  let W := A+C*(c+3)
  have e : a.graph.E ≤ W*(n*SharpETH.officialDensity n) :=
    physical_wires_at_density a.m.a a.m.d (by omega) hJ hK a.m.legal hmode hinc
  have b : a.graph.E ≤ (W+2)*(n*SharpETH.officialDensity n) :=
    e.trans (Nat.mul_le_mul_right _ (by omega))
  apply SharpETH.officialDense_fee hn
  · exact_mod_cast (show 2 ≤ W+2 by omega)
  · exact_mod_cast b
  · exact actual_maximum_le_group_width a _ hgroup

/-- The charged D1 expression uses the actual maximum (not a changed
layout or a fabricated maximum). This specialization needs a genuine
nonempty graph to show the degree is positive. -/
theorem actual_positive_mode_fee_at_density (a : Environment)
    {n K A C c : Nat}
    (hn : 20 ≤ n) (positiveE : 0 < a.graph.E)
    (hJ : a.m.a.J*a.m.a.J ≤ A*n) (hK : K ≤ C*n)
    (hmode : (∑ q, a.m.d q) ≤ K)
    (hinc : (∑ q, (sAt a.m.a a.m.d q).b.Ngh) ≤ K*(Nat.clog 2 n)^c)
    (hgroup : ∀ s g, (a.m.group s g (fun _ => false)).totalWidth ≤
      Nat.ceil (((n : ℝ)*SharpETH.officialDensity n)^(9/10 : ℝ))) :
    Paper7.CircuitBlocks.fee a.graph.E (maximum a.graph) ≤
      (2*((A+C*(c+3)+2 : Nat) : ℝ)*Real.sqrt 10)*SharpETH.generalScale n := by
  let W := A+C*(c+3)+2
  let s : ℝ := (n : ℝ)*SharpETH.officialDensity n
  have hOne : 1 ≤ SharpETH.officialDensity n :=
    SharpETH.officialDensity_eventually 1 n (by norm_num; omega)
  have hnR : (20 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1 < s := by
    have hdR : (1 : ℝ) ≤ SharpETH.officialDensity n := by exact_mod_cast hOne
    have h := le_mul_of_one_le_right (show (0 : ℝ) ≤ n from Nat.cast_nonneg _) hdR
    dsimp only [s]
    linarith
  have e : a.graph.E ≤ (A+C*(c+3))*(n*SharpETH.officialDensity n) :=
    physical_wires_at_density a.m.a a.m.d (by omega) hJ hK a.m.legal hmode hinc
  have b : a.graph.E ≤ W*(n*SharpETH.officialDensity n) :=
    e.trans (Nat.mul_le_mul_right _ (by dsimp [W]; omega))
  have bR : (a.graph.E : ℝ) ≤ W*s := by
    dsimp only [s]
    exact_mod_cast b
  have wR : (2 : ℝ) ≤ W := by exact_mod_cast (show 2 ≤ W by dsimp [W]; omega)
  have cap : maximum a.graph ≤ Nat.ceil (s^(9/10 : ℝ)) :=
    actual_maximum_le_group_width a _ hgroup
  have dR : (maximum a.graph : ℝ) ≤ 2*s^(9/10 : ℝ) :=
    (show (maximum a.graph : ℝ) ≤ ((max (maximum a.graph) (Nat.ceil (s^(9/10 : ℝ))) : Nat) : ℝ)
      from by exact_mod_cast (Nat.le_max_left (maximum a.graph) (Nat.ceil (s^(9/10 : ℝ))))).trans
      (SharpETH.DenseRate.ceil_degree_envelope hs cap)
  calc
    _ ≤ ((W : ℝ)*Real.sqrt 10)*(s/Real.sqrt (Real.logb 2 s)) :=
      SharpETH.DenseRate.native_fee_envelope hs wR bR (actual_positive_maximum a positiveE) dR
    _ ≤ ((W : ℝ)*Real.sqrt 10)*(2*SharpETH.generalScale n) :=
      mul_le_mul_of_nonneg_left (SharpETH.officialDense_scale hn) (by positivity)
    _ = _ := by dsimp only [W]; ring

#print axioms actual_positive_mode_fee_at_density

#print axioms actual_group_degree_le_width
#print axioms actual_maximum_le_group_width
#print axioms actual_positive_maximum
#print axioms actual_mode_fee_at_density
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
