import Paper7.FinitePrecisionSchedule

/-! The least canonical cell depth is exactly the least maximum path weight.
This covers all word-valued tables, including empty boxes and width zero. -/

namespace Paper7.FinitePrecision

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {side : ι → ℕ}

theorem singleton_depth (u : ℕ) : depthOfSchedule [2^u-1] = u := by
  have hpos : 0 < 2^u := by positivity
  have hsub : 2^u-1+1 = 2^u := by omega
  simp only [depthOfSchedule, zero_add, hsub, Nat.log_pow (by decide : 1 < 2)]

theorem canonical_iff_local (u w : ℕ) (f : Box side → Word w) :
    CanonicalLocal u w f ↔ Local u w f := by
  constructor
  · intro h
    have hc : CanonicalLocal (depthOfSchedule [2^u-1]) w f := by simpa only [singleton_depth] using h
    simpa only [singleton_depth] using staged_local (staged_of_canonical hc)
  · exact maximal_class_program

theorem exists_local_depth (w : ℕ) (f : Box side → Word w) : ∃ u, Local u w f := by
  classical
  let u := Finset.univ.sup side
  refine ⟨u, (canonical_iff_local u w f).mp ?_⟩
  intro r
  let onClass (x : Box side) : Prop :=
    ∀ i, ((x i).val : ℤ) ≡ ((r i).val : ℤ) [ZMOD (2 : ℤ)^u]
  have unique {x y : Box side} (hx : onClass x) (hy : onClass y) : x = y := by
    funext i
    apply Fin.ext
    have bound (z : Box side) : (z i).val < 2^u :=
      lt_of_lt_of_le (z i).isLt (le_trans (Finset.le_sup (f := side) (Finset.mem_univ i))
        (Nat.le_of_lt Nat.lt_two_pow_self))
    have hm := (Int.natCast_modEq_iff.mp
      (show ((x i).val : ℤ) ≡ ((y i).val : ℤ) [ZMOD ((2^u : ℕ) : ℤ)] by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using (hx i).trans (hy i).symm))
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (bound x), Nat.mod_eq_of_lt (bound y)] using hm
  by_cases hp : ∃ x, onClass x
  · obtain ⟨x0,h0⟩ := hp
    refine ⟨MvPolynomial.C ((f x0).val : ℤ), fun x hx => ?_⟩
    rw [unique hx h0]
    simp only [MvPolynomial.eval_C, Int.cast_natCast, ZMod.natCast_zmod_val]
  · exact ⟨0, fun x hx => False.elim (hp ⟨x,hx⟩)⟩

noncomputable def precisionDepth (w : ℕ) (f : Box side → Word w) : ℕ := by
  classical
  exact Nat.find (exists_local_depth w f)

theorem precisionDepth_le_iff (u w : ℕ) (f : Box side → Word w) :
    precisionDepth w f ≤ u ↔ Local u w f := by
  classical
  exact ⟨local_mono (Nat.find_spec (exists_local_depth w f)), Nat.find_min' (exists_local_depth w f)⟩

/-- A fixed list of phase caps suffices precisely when its sum of floor logs
reaches the table's geometric precision depth. -/
theorem staged_iff_depth_le (caps : List ℕ) (w : ℕ) (f : Box side → Word w) :
    Staged side caps w f ↔ precisionDepth w f ≤ depthOfSchedule caps :=
  (staged_iff_local caps w f).trans (precisionDepth_le_iff _ _ _).symm

omit [Fintype ι] [DecidableEq ι] in
/-- The actual normalized gate derivation extracted from a staged program
has longest-path charge no greater than the sum of the advertised layer caps. -/
theorem staged_exists_path {caps w} {f : Box side → Word w} (hf : Staged side caps w f) :
    ∃ u ≤ depthOfSchedule caps, PathGate side u w f := by
  induction hf with
  | input caps w i => exact ⟨0, Nat.zero_le _, PathGate.input w i⟩
  | constant caps w z => exact ⟨0, Nat.zero_le _, PathGate.constant w z⟩
  | add _ _ hf hg =>
    obtain ⟨u,hu,hf⟩ := hf
    obtain ⟨v,hv,hg⟩ := hg
    exact ⟨max u v, max_le hu hv, hf.add hg⟩
  | sub _ _ hf hg =>
    obtain ⟨u,hu,hf⟩ := hf
    obtain ⟨v,hv,hg⟩ := hg
    exact ⟨max u v, max_le hu hv, hf.sub hg⟩
  | mul _ _ hf hg =>
    obtain ⟨u,hu,hf⟩ := hf
    obtain ⟨v,hv,hg⟩ := hg
    exact ⟨max u v, max_le hu hv, hf.mul hg⟩
  | reciprocal _ h hg =>
    obtain ⟨u,hu,hg⟩ := hg
    exact ⟨u,hu,hg.reciprocal h⟩
  | project h _ hg =>
    obtain ⟨u,hu,hg⟩ := hg
    exact ⟨u,hu,hg.project h⟩
  | carry a _ hg =>
    obtain ⟨u,hu,hg⟩ := hg
    exact ⟨u,hu.trans (Nat.le_add_right _ _),hg⟩
  | divide hmax _ hlegal hg =>
    obtain ⟨u,hu,hg⟩ := hg
    exact ⟨_, Nat.add_le_add hu (Nat.log_mono_right (Nat.succ_le_succ hmax)), hg.shift hlegal⟩

/-- Both attainment and the universal lower bound in the original path
metric, allowing arbitrary arrangements of actual legal public shifts. -/
theorem least_path_weight (w : ℕ) (f : Box side → Word w) :
    PathGate side (precisionDepth w f) w f ∧
      ∀ u, PathGate side u w f → precisionDepth w f ≤ u := by
  let d := precisionDepth w f
  have hmin (u : ℕ) (hu : PathGate side u w f) : d ≤ u :=
    (precisionDepth_le_iff _ _ _).mpr (pathGate_local hu)
  have hs : Staged side [2^d-1] w f :=
    (staged_iff_depth_le _ _ _).mpr (by simp [singleton_depth,d])
  obtain ⟨u,hcap,hu⟩ := staged_exists_path hs
  have hEq := le_antisymm (hmin u hu) (by simpa only [singleton_depth] using hcap)
  refine ⟨?_,hmin⟩
  change PathGate side d w f
  rw [hEq]
  exact hu

#print axioms canonical_iff_local
#print axioms exists_local_depth
#print axioms staged_iff_depth_le
#print axioms least_path_weight

end Paper7.FinitePrecision
