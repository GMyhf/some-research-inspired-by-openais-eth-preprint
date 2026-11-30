import Paper7.FinitePrecisionRefinement

/-! A concrete q^k-trace counterexample at exactly one precision digit
below the sufficient full-ball bound. All branches are realized and the
selector depends only on the prescribed finite precision of its input. -/

namespace Paper7.RadixGrid

open scoped BigOperators

variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]

private theorem prefix_unique {q : ℕ} (hq : 1<q) (π : R) (hπ0 : π≠0)
    (hπ : IsLocalRing.residue R π=0) (digit : Fin q→R) (h0 : digit (digitIndex q hq 0)=0)
    (hsep : Function.Injective (fun r => IsLocalRing.residue R (digit r)))
    (k : ℕ) (u v : Fin (q^k)) (he : π^k ∣ node q hq π digit u-node q hq π digit v) : u=v := by
  by_contra hn
  have huv : u.val≠v.val := fun h => hn (Fin.ext h)
  have ha := difference_associated q hq π hπ digit h0 hsep k u.val v.val u.isLt v.isLt huv
  have hnu : ¬IsUnit π := fun h => ((IsLocalRing.residue_ne_zero_iff_isUnit π).mpr h) hπ
  have hh := (pow_dvd_pow_iff hπ0 hnu).mp (ha.dvd_iff_dvd_right.mp he)
  cases k with
  | zero =>
    have hu := u.isLt
    have hv := v.isLt
    simp only [pow_zero] at hu hv
    omega
  | succ k =>
    have hg (j : ℕ) : (if u.val%q^(j+1)=v.val%q^(j+1) then 1 else 0) ≤ 1 := by split <;> omega
    have hlow : (∑ j ∈ Finset.range k,if u.val%q^(j+1)=v.val%q^(j+1) then 1 else 0)≤k := by
      simpa using Finset.sum_le_sum (fun j (_ : j∈Finset.range k) => hg j)
    simp only [commonDigits,Finset.sum_range_succ,Nat.mod_eq_of_lt u.isLt,Nat.mod_eq_of_lt v.isLt,
      if_neg huv,add_zero] at hh
    omega

/-- A canonical selector for the low k digits, surjective on the true
input domain and stable under congruence modulo pi^k. -/
theorem prefix_selector {q : ℕ} (hq : 1<q) (π : R) (hπ0 : π≠0)
    (hπ : IsLocalRing.residue R π=0) (digit : Fin q→R) (h0 : digit (digitIndex q hq 0)=0)
    (hsep : Function.Injective (fun r => IsLocalRing.residue R (digit r)))
    (hcover : ∀ z : R, ∃ t, π ∣ z-digit t) (k : ℕ) :
    ∃ sel : R→Fin (q^k), (∀z,π^k ∣ z-node q hq π digit (sel z)) ∧
      (∀u : Fin (q^k),sel (node q hq π digit u)=u) ∧
      ∀z w, π^k∣z-w → sel z=sel w := by
  classical
  choose u hu hf using approximate_by_node q hq π digit h0 hcover k
  let sel (z : R) : Fin (q^k) := ⟨u z,hu z⟩
  refine ⟨sel,hf,?_,?_⟩
  · intro t
    exact (prefix_unique hq π hπ0 hπ digit h0 hsep k t (sel _) (hf _)).symm
  · intro z w h
    apply prefix_unique hq π hπ0 hπ digit h0 hsep k
    convert dvd_add (dvd_sub h (hf z)) (hf w) using 1
    ring

noncomputable def traceWitness {q : ℕ} (hq : 1<q) (π : R) (digit : Fin q→R)
    (b k d : ℕ) (u : Fin (q^k)) : Polynomial R :=
  ∏ j ∈ Finset.range d, (Polynomial.X-Polynomial.C (π^b*(node q hq π digit u+π^k*node q hq π digit j)))

omit [IsDomain R] [IsLocalRing R] in
private theorem traceWitness_eval {q : ℕ} (hq : 1<q) (π : R) (digit : Fin q→R)
    (b k d : ℕ) (u : Fin (q^k)) (z : R) :
    (traceWitness hq π digit b k d u).eval (π^b*(node q hq π digit u+π^k*z)) =
      π^((b+k)*d)*productAt q hq π digit d z := by
  classical
  simp only [traceWitness,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  have he (j : ℕ) : π^b*(node q hq π digit u+π^k*z)-
      π^b*(node q hq π digit u+π^k*node q hq π digit j)=π^(b+k)*(z-node q hq π digit j) := by
    rw [pow_add]; ring
  simp only [he,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,← pow_mul,productAt]

/-- Precise resource and failure statement for J=q^k arbitrary digit
branches. The same polynomial on each branch has residue X^d. -/
theorem sharp_full_ball_traces {q : ℕ} (hq : 1<q) (π : R) (hπ0 : π≠0)
    (hπ : IsLocalRing.residue R π=0) (digit : Fin q→R) (h0 : digit (digitIndex q hq 0)=0)
    (hsep : Function.Injective (fun r => IsLocalRing.residue R (digit r)))
    (hcover : ∀ z : R, ∃ t, π ∣ z-digit t) (b k d : ℕ) (hb : 0<b) (hd : 0<d) :
    let e := (b+k)*d+factorialLoss q d
    ∃ sel : R→Fin (q^k),
      (∀ z w, π^e ∣ π^b*z-π^b*w → sel z=sel w) ∧
      (∀u : Fin (q^k),sel (node q hq π digit u)=u) ∧
      (∀u,(traceWitness hq π digit b k d u).map (IsLocalRing.residue R)=Polynomial.X^d) ∧
      (∀z,π^e ∣ (traceWitness hq π digit b k d (sel z)).eval (π^b*z)) ∧
      ∀u : Fin (q^k), ∃z : R,sel z=u ∧
        ¬π^(e+1) ∣ (traceWitness hq π digit b k d u).eval (π^b*z) := by
  classical
  dsimp only
  obtain ⟨sel,agree,onto,stable⟩ := prefix_selector hq π hπ0 hπ digit h0 hsep hcover k
  refine ⟨sel,?_,onto,?_,?_,?_⟩
  · intro z w h
    apply stable z w
    have he := (pow_dvd_pow π ((Nat.le_mul_of_pos_right (b+k) hd).trans (Nat.le_add_right _ _))).trans h
    rw [pow_add,← mul_sub,mul_dvd_mul_iff_left (pow_ne_zero _ hπ0)] at he
    exact he
  · intro u
    change (Polynomial.mapRingHom (IsLocalRing.residue R)) (∏ j ∈ Finset.range d,
      (Polynomial.X-Polynomial.C (π^b*(node q hq π digit u+π^k*node q hq π digit j))))=_
    simp only [map_prod,map_sub,Polynomial.coe_mapRingHom,Polynomial.map_X,Polynomial.map_C,map_mul,map_pow,
      hπ,zero_pow hb.ne',zero_mul,Polynomial.C_0,sub_zero,Finset.prod_const,Finset.card_range]
  · intro z
    let t := sel z
    change π^((b+k)*d+factorialLoss q d) ∣ (traceWitness hq π digit b k d t).eval (π^b*z)
    obtain ⟨w,hw⟩ := agree z
    have he : z=node q hq π digit t+π^k*w := by dsimp [t]; linear_combination hw
    rw [he,traceWitness_eval]
    rw [pow_add]
    exact mul_dvd_mul_left _ (ball_product_divisible q hq π hπ digit h0 hsep hcover d w)
  · intro u
    let z := node q hq π digit u+π^k*node q hq π digit d
    have hsel : sel z=u := (stable z (node q hq π digit u) (by simp [z])).trans (onto u)
    refine ⟨z,hsel,?_⟩
    rw [show z=node q hq π digit u+π^k*node q hq π digit d from rfl,traceWitness_eval]
    have ha := (Associated.refl (π^((b+k)*d))).mul_mul (ball_product_at_node q hq π hπ digit h0 hsep d)
    rw [← pow_add] at ha
    intro hx
    have hn : ¬IsUnit π := fun h => ((IsLocalRing.residue_ne_zero_iff_isUnit π).mpr h) hπ
    exact Nat.not_succ_le_self _ ((pow_dvd_pow_iff hπ0 hn).mp (ha.dvd_iff_dvd_right.mp hx))

#print axioms prefix_selector
#print axioms sharp_full_ball_traces

end Paper7.RadixGrid
