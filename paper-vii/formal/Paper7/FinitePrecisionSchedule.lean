import Paper7.FinitePrecisionChart
import Paper7.FinitePrecisionPath

/-! A finite list specifies the allowed parallel quotient layers. Each
quotient in the newest layer can only consume data from earlier layers. Its
suffix may use unrestricted ordinary arithmetic at lawful word widths. -/

namespace Paper7.FinitePrecision

open NativeComplexity
open scoped BigOperators

variable {ι : Type*} {side : ι → ℕ}

/-- Caps are stored newest first. A carry reuses earlier values. -/
inductive Staged (side : ι → ℕ) : List ℕ → (w : ℕ) → (Box side → Word w) → Prop
  | input (caps : List ℕ) (w : ℕ) (i : ι) : Staged side caps w (fun x => ((x i).val : Word w))
  | constant (caps : List ℕ) (w : ℕ) (z : ℤ) : Staged side caps w (fun _ => (z : Word w))
  | add {caps w f g} : Staged side caps w f → Staged side caps w g →
      Staged side caps w (fun x => f x + g x)
  | sub {caps w f g} : Staged side caps w f → Staged side caps w g →
      Staged side caps w (fun x => f x - g x)
  | mul {caps w f g} : Staged side caps w f → Staged side caps w g →
      Staged side caps w (fun x => f x * g x)
  | reciprocal {caps w f g} : Staged side caps w f → (∀ x, f x * g x = 1) →
      Staged side caps w g
  | project {caps w v f} (h : v ≤ w) : Staged side caps w f →
      Staged side caps v (fun x => narrow h (f x))
  | carry {caps w f} (a : ℕ) : Staged side caps w f → Staged side (a::caps) w f
  | divide {caps a b w f} (hb : b ≤ a) : Staged side caps (b+w) f → (∀ x, 2^b ∣ (f x).val) →
      Staged side (a::caps) w (fun x => publicShift w b (f x))

def depthOfSchedule : List ℕ → ℕ
  | [] => 0
  | a::caps => depthOfSchedule caps + Nat.log 2 (a+1)

theorem staged_local [Fintype ι] [DecidableEq ι] {caps w} {f : Box side → Word w}
    (hf : Staged side caps w f) : Local (depthOfSchedule caps) w f := by
  induction hf with
  | input caps w i => exact wordGate_local _ (WordGate.input w i)
  | constant caps w z => exact wordGate_local _ (WordGate.constant w z)
  | add _ _ ih ig => exact fun r n h => (ih r n h).add (ig r n h)
  | sub _ _ ih ig => exact fun r n h => (ih r n h).sub (ig r n h)
  | mul _ _ ih ig => exact fun r n h => (ih r n h).mul (ig r n h)
  | reciprocal _ hu ih => exact fun r n h => (ih r n h).reciprocal (fun _ => hu _)
  | project hd _ ih => exact fun r n h => (ih r n h).project hd
  | carry a _ ih => exact local_mono ih (Nat.le_add_right _ _)
  | divide hb _ hlegal ih =>
    exact local_mono (local_public_shift ih hlegal)
      (Nat.add_le_add_left (Nat.log_mono_right (Nat.succ_le_succ hb)) _)

/-- An integer table for which the schedule supplies any requested finite
precision. Each construction uses a finite number of input digits. -/
def Ready (side : ι → ℕ) (caps : List ℕ) (f : Box side → ℤ) : Prop :=
  ∀ w, Staged side caps w (fun x => (f x : Word w))

variable {caps : List ℕ}

private theorem rconst (z : ℤ) : Ready side caps (fun _ => z) :=
  fun w => Staged.constant caps w z

private theorem radd {f g : Box side → ℤ} (hf : Ready side caps f) (hg : Ready side caps g) :
    Ready side caps (fun x => f x+g x) := by
  intro w
  simpa only [Int.cast_add] using (hf w).add (hg w)

private theorem rsub {f g : Box side → ℤ} (hf : Ready side caps f) (hg : Ready side caps g) :
    Ready side caps (fun x => f x-g x) := by
  intro w
  simpa only [Int.cast_sub] using (hf w).sub (hg w)

private theorem rmul {f g : Box side → ℤ} (hf : Ready side caps f) (hg : Ready side caps g) :
    Ready side caps (fun x => f x*g x) := by
  intro w
  simpa only [Int.cast_mul] using (hf w).mul (hg w)

private theorem rpow {f : Box side → ℤ} (hf : Ready side caps f) (n : ℕ) :
    Ready side caps (fun x => f x^n) := by
  induction n with
  | zero => simpa using (rconst (side := side) (caps := caps) 1)
  | succ n ih => simpa only [pow_succ] using rmul ih hf

private theorem rsum {J : Type*} (S : Finset J) (f : J → Box side → ℤ)
    (hf : ∀ j ∈ S, Ready side caps (f j)) : Ready side caps (fun x => ∑ j ∈ S, f j x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (rconst (side := side) (caps := caps) 0)
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact radd (hf j (by simp)) (ih (fun k hk => hf k (by simp [hk])))

private theorem rprod {J : Type*} (S : Finset J) (f : J → Box side → ℤ)
    (hf : ∀ j ∈ S, Ready side caps (f j)) : Ready side caps (fun x => ∏ j ∈ S, f j x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (rconst (side := side) (caps := caps) 1)
  | @insert j S hj ih =>
    simp only [Finset.prod_insert hj]
    exact rmul (hf j (by simp)) (ih (fun k hk => hf k (by simp [hk])))

private theorem rpoly {f : Box side → ℤ} (hf : Ready side caps f) (P : Polynomial ℤ) :
    Ready side caps (fun x => P.eval (f x)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa using radd hp hq
  | monomial n b => simpa using rmul (rconst b) (rpow hf n)

private theorem rmvpoly {J : Type*} (f : J → Box side → ℤ) (hf : ∀ i, Ready side caps (f i))
    (P : MvPolynomial J ℤ) : Ready side caps (fun x => MvPolynomial.eval (fun i => f i x) P) := by
  induction P using MvPolynomial.induction_on with
  | C z => simpa using (rconst (side := side) (caps := caps) z)
  | add p q hp hq => simpa using radd hp hq
  | mul_X p i hp => simpa using rmul hp (hf i)

private theorem rcarry {f : Box side → ℤ} (hf : Ready side caps f) (a : ℕ) :
    Ready side (a::caps) f := fun w => (hf w).carry a

private theorem as_word_eq {w : ℕ} {u v : ℤ} (h : u ≡ v [ZMOD (2 : ℤ)^w]) :
    (u : Word w) = (v : Word w) := by
  apply (ZMod.intCast_eq_intCast_iff u v (2^w)).2
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

private theorem canonical_word_modEq (w : ℕ) (z : ℤ) :
    ((z : Word w).val : ℤ) ≡ z [ZMOD (2 : ℤ)^w] := by
  have h := (ZMod.intCast_eq_intCast_iff ((z : Word w).val : ℤ) z (2^w)).mp
    (by simpa only [Int.cast_natCast] using ZMod.natCast_zmod_val (z : Word w))
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

private theorem ready_divide {a b : ℕ} (hb : b ≤ a) {n f : Box side → ℤ} (hn : Ready side caps n)
    (he : ∀ x, n x = 2^b * f x) : Ready side (a::caps) f := by
  intro w
  have hs (x : Box side) := (wordShift_iff w b (f x) (n x : Word (b+w))).mpr
    ((canonical_word_modEq (b+w) (n x)).trans (he x ▸ Int.ModEq.rfl))
  have hg := Staged.divide hb (hn (b+w)) (fun x => (hs x).1)
  exact (funext (fun x => (hs x).2)) ▸ hg

private theorem ready_delta_numerator {f : Box side → ℤ} (hf : Ready side caps f) (j : ℕ) :
    Ready side caps (fun x => deltaNumerator (f x) j) := by
  induction j with
  | zero => exact hf
  | succ j ih => exact rsub (rmul (rconst _) ih) (rpow ih 2)

theorem ready_fermat_feature {f : Box side → ℤ} (hf : Ready side caps f) (a j : ℕ)
    (hj : shiftWeight j ≤ a) : Ready side (a::caps) (fun x => deltaIter (f x) j) :=
  ready_divide hj (ready_delta_numerator hf j) (fun x => deltaNumerator_correct (f x) j)

private theorem parity_flag {f : Box side → ℤ} (hf : Ready side caps f) :
    Ready side caps (fun x => if f x ≡ 0 [ZMOD 2] then 1 else 0) := by
  intro w
  have hg := (rsub (rconst 1) (rpow hf (2^w))) w
  convert hg using 1
  funext x
  apply as_word_eq
  have h := (parity_power (f x) w).sub_left 1
  by_cases he : f x ≡ 0 [ZMOD 2] <;> simpa [he] using h.symm

private theorem fermat_class_flag {f : Box side → ℤ} (s : ℕ) (r : ℤ)
    (hav : ∀ j < s, Ready side caps (fun x => deltaIter (f x) j)) :
    Ready side caps (fun x => if f x ≡ r [ZMOD (2 : ℤ)^s] then 1 else 0) := by
  induction s with
  | zero => simpa [Int.ModEq] using (rconst (side := side) (caps := caps) 1)
  | succ s ih =>
    have hprev := ih (fun j hj => hav j (by omega))
    have hdiff := rsub (hav s (by omega)) (rconst (deltaIter r s))
    convert rmul hprev (parity_flag hdiff) using 1
    funext x
    have hp : deltaIter (f x) s - deltaIter r s ≡ 0 [ZMOD 2] ↔
        deltaIter (f x) s ≡ deltaIter r s [ZMOD 2] := by
      rw [Int.modEq_zero_iff_dvd, Int.modEq_iff_dvd]
      exact dvd_sub_comm
    simp only [fermat_next_digit_iff, hp]
    split_ifs <;> simp_all

private theorem shift_cap {s a j : ℕ} (hs : 2^s-1 ≤ a) (hj : j ≤ s) : shiftWeight j ≤ a := by
  rw [shiftWeight_eq]
  exact (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 2) hj) 1).trans hs

/-- A legal parallel layer produces a literal indicator for any prescribed
lower-digit block, at every output precision and without branching. -/
theorem stage_class_flag {a s : ℕ} (hs : 2^s-1 ≤ a) {f : Box side → ℤ} (hf : Ready side caps f)
    (r : ℤ) : Ready side (a::caps) (fun x => if f x ≡ r [ZMOD (2 : ℤ)^s] then 1 else 0) :=
  fermat_class_flag s r fun j hj => ready_fermat_feature hf a j (shift_cap hs hj.le)

private def residueIndex (s : ℕ) (n : ℤ) : Fin (2^s) :=
  ⟨(n % (2 : ℤ)^s).toNat, by
    have hn := Int.emod_nonneg n (show (2 : ℤ)^s ≠ 0 by positivity)
    have ht := Int.emod_lt_of_pos n (show (0 : ℤ) < 2^s by positivity)
    exact_mod_cast (show (((n % (2 : ℤ)^s).toNat : ℕ) : ℤ) < ((2^s : ℕ) : ℤ) by
      simpa only [Int.toNat_of_nonneg hn, Nat.cast_pow, Nat.cast_ofNat] using ht)⟩

private theorem residueIndex_cast (s : ℕ) (n : ℤ) :
    ((residueIndex s n).val : ℤ) = n % (2 : ℤ)^s :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

private theorem congr_residue_iff (s : ℕ) (n : ℤ) (r : Fin (2^s)) :
    n ≡ (r.val : ℤ) [ZMOD (2 : ℤ)^s] ↔ residueIndex s n = r := by
  have hr : (r.val : ℤ) < 2^s := by exact_mod_cast r.isLt
  rw [Int.ModEq, Int.emod_eq_of_lt (by positivity : (0 : ℤ) ≤ r.val) hr,
    ← residueIndex_cast s n, Fin.ext_iff]
  exact_mod_cast Iff.rfl

/-- The same parallel layer jointly makes the remaining quotient word
available at every requested precision. The branchless witness sums charts
using polynomial indicator wires. -/
theorem stage_floor_div {a s : ℕ} (hs : 2^s-1 ≤ a) {f : Box side → ℤ} (hf : Ready side caps f) :
    Ready side (a::caps) (fun x => f x / 2^s) := by
  classical
  intro w
  let value (r : Fin (2^s)) (x : Box side) : ℤ :=
    (if f x ≡ (r.val : ℤ) [ZMOD (2 : ℤ)^s] then 1 else 0) *
      (inverseChart (r.val : ℤ) s w).eval (deltaIter (f x) s)
  have hv (r : Fin (2^s)) : Ready side (a::caps) (value r) :=
    rmul (stage_class_flag hs hf r.val) (rpoly
      (ready_fermat_feature hf a s (shift_cap hs le_rfl)) _)
  have hg := (rsum Finset.univ value (fun r _ => hv r)) w
  convert hg using 1
  funext x
  apply as_word_eq
  let i := residueIndex s (f x)
  have he : (i.val : ℤ) + 2^s*(f x / 2^s) = f x := by
    rw [show (i.val : ℤ) = f x % (2 : ℤ)^s from residueIndex_cast _ _]
    exact Int.emod_add_mul_ediv _ _
  have hchart := inverse_fermat_chart (i.val : ℤ) (f x / 2^s) s w
  rw [he] at hchart
  simpa only [value, congr_residue_iff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, i] using hchart.symm

/-- Refinements concatenate along a public schedule; a residue test of the
whole input splits into the previous residue test and the next block test. -/
private theorem radix_modEq (x r : ℤ) (u s : ℕ) :
    x ≡ r [ZMOD (2 : ℤ)^(u+s)] ↔ x ≡ r [ZMOD (2 : ℤ)^u] ∧
      x / 2^u ≡ r / 2^u [ZMOD (2 : ℤ)^s] := by
  let m := (2 : ℤ)^u
  let n := (2 : ℤ)^s
  have hm : m ≠ 0 := by dsimp [m]; positivity
  rw [pow_add]
  change x ≡ r [ZMOD m*n] ↔ x ≡ r [ZMOD m] ∧ x/m ≡ r/m [ZMOD n]
  constructor
  · intro h
    have h0 := h.of_dvd (dvd_mul_right m n)
    obtain ⟨q,hq⟩ := Int.modEq_iff_add_fac.mp h.symm
    refine ⟨h0, Int.ModEq.symm (Int.modEq_iff_add_fac.mpr ⟨q, ?_⟩)⟩
    rw [hq, mul_assoc, Int.add_mul_ediv_left _ _ hm]
  · rintro ⟨h0,h1⟩
    obtain ⟨q,hq⟩ := Int.modEq_iff_add_fac.mp h1.symm
    have decomp := Int.emod_add_mul_ediv x m
    rw [h0.eq, hq, mul_add, ← add_assoc, Int.emod_add_mul_ediv] at decomp
    exact Int.ModEq.symm (Int.modEq_iff_add_fac.mpr ⟨q, by simpa [mul_assoc] using decomp.symm⟩)

private theorem cap_admits_depth (a : ℕ) : 2^(Nat.log 2 (a+1))-1 ≤ a := by
  have h := Nat.pow_log_le_self 2 (show a+1 ≠ 0 by omega)
  omega

/-- Every coordinate quotient and every specified coordinate residue indicator
are simultaneously expressible after the scheduled layers at any width. -/
theorem schedule_coordinates (caps : List ℕ) (i : ι) :
    Ready side caps (fun x => ((x i).val : ℤ) / 2^(depthOfSchedule caps)) ∧
    ∀ r : ℤ, Ready side caps
      (fun x => if ((x i).val : ℤ) ≡ r [ZMOD (2 : ℤ)^(depthOfSchedule caps)] then 1 else 0) := by
  induction caps with
  | nil =>
    constructor
    · intro w
      simpa [depthOfSchedule] using Staged.input (side := side) [] w i
    · intro r
      simpa [depthOfSchedule, Int.ModEq] using (rconst (side := side) (caps := []) 1)
  | cons a caps ih =>
    let u := depthOfSchedule caps
    let s := Nat.log 2 (a+1)
    obtain ⟨hd,hf⟩ := ih
    constructor
    · have h := stage_floor_div (s := s) (cap_admits_depth a) hd
      simpa only [depthOfSchedule, ← pow_add, Int.ediv_ediv (by positivity : (0 : ℤ) ≤ 2^u),
        u, s] using h
    · intro r
      have h := rmul (rcarry (hf r) a) (stage_class_flag (s := s) (cap_admits_depth a) hd (r/2^u))
      convert h using 1
      funext x
      change (if ((x i).val : ℤ) ≡ r [ZMOD (2 : ℤ)^(u+s)] then 1 else 0) = _
      simp only [radix_modEq]
      dsimp only [u, s]
      split_ifs <;> simp_all

private theorem congr_nat_residue (u n : ℕ) (r : Fin (2^u)) :
    (n : ℤ) ≡ (r.val : ℤ) [ZMOD (2 : ℤ)^u] ↔ n % 2^u = r.val := by
  have h : (n : ℤ) ≡ (r.val : ℤ) [ZMOD ((2^u : ℕ) : ℤ)] ↔ n ≡ r.val [MOD 2^u] :=
    Int.natCast_modEq_iff
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.ModEq, Nat.mod_eq_of_lt r.isLt] using h

/-- One integral polynomial in the normalized coordinates for each canonical
residue vector. Classes with no input points satisfy the universal condition. -/
def CanonicalLocal (u w : ℕ) (f : Box side → Word w) : Prop :=
  ∀ r : ι → Fin (2^u), ∃ P : MvPolynomial ι ℤ, ∀ x : Box side,
    (∀ i, ((x i).val : ℤ) ≡ ((r i).val : ℤ) [ZMOD (2 : ℤ)^u]) →
    (MvPolynomial.eval (fun i => ((x i).val : ℤ) / 2^u) P : Word w) = f x

theorem maximal_class_program {u w : ℕ} {f : Box side → Word w} (hf : Local u w f)
    (r : ι → Fin (2^u)) :
    ∃ P : MvPolynomial ι ℤ, ∀ x : Box side,
      (∀ i, ((x i).val : ℤ) ≡ ((r i).val : ℤ) [ZMOD (2 : ℤ)^u]) →
      (MvPolynomial.eval (fun i => ((x i).val : ℤ) / 2^u) P : Word w) = f x := by
  classical
  by_cases hpop : ∃ x : Box side, ∀ i, ((x i).val : ℤ) ≡ ((r i).val : ℤ) [ZMOD (2 : ℤ)^u]
  · obtain ⟨x0,h0⟩ := hpop
    have hsmall (i : ι) : (r i).val < side i := by
      have hres := (congr_nat_residue u (x0 i).val (r i)).mp (h0 i)
      rw [← hres]
      exact lt_of_le_of_lt (Nat.mod_le _ _) (x0 i).isLt
    let last (i : ι) := (side i - 1 - (r i).val) / 2^u
    have hfit : Fits side u (fun i => (r i).val) last := by
      intro i
      have hle := Nat.mul_div_le (side i-1-(r i).val) (2^u)
      have hi := hsmall i
      dsimp only [last]
      omega
    obtain ⟨P,hP⟩ := wordGate_representation (hf (fun i => (r i).val) last hfit)
    refine ⟨P, fun x hx => ?_⟩
    have decomp (i : ι) : (r i).val + 2^u*((x i).val/2^u) = (x i).val := by
      rw [← (congr_nat_residue u (x i).val (r i)).mp (hx i)]
      exact Nat.mod_add_div _ _
    let y : ClosedBox last := fun i => ⟨(x i).val/2^u, by
      apply Nat.lt_succ_of_le
      apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^u)).mpr
      rw [Nat.mul_comm]
      have hh := decomp i
      have hi := (x i).isLt
      omega⟩
    have hpoint : cellPoint u _ last hfit y = x := by
      funext i
      exact Fin.ext (decomp i)
    have hn (i : ι) : ((y i).val : ℤ) = ((x i).val : ℤ)/2^u := by
      simp only [y, Int.natCast_ediv, Nat.cast_pow, Nat.cast_ofNat]
    have hh := congrFun hP y
    simpa only [evaluateWord, hn, hpoint] using hh
  · exact ⟨0, fun x hx => False.elim (hpop ⟨x,hx⟩)⟩

/-- Every actual table that is locally integral at the admitted weighted depth
can be computed with exactly this list of parallel exponent caps. This result
places no restriction on the size of ordinary arithmetic between layers. -/
theorem staged_of_canonical [Fintype ι] [DecidableEq ι] {caps : List ℕ} {w : ℕ}
    {f : Box side → Word w} (hf : CanonicalLocal (depthOfSchedule caps) w f) : Staged side caps w f := by
  classical
  let u := depthOfSchedule caps
  let tag (x : Box side) : ι → Fin (2^u) := fun i => residueIndex u ((x i).val : ℤ)
  let flag (r : ι → Fin (2^u)) (x : Box side) : ℤ := if tag x = r then 1 else 0
  have flagReady (r : ι → Fin (2^u)) : Ready side caps (flag r) := by
    have hprod := rprod (side := side) (caps := caps) Finset.univ
      (fun i x => if ((x i).val : ℤ) ≡ ((r i).val : ℤ) [ZMOD (2 : ℤ)^u] then 1 else 0)
      (fun i _ => (schedule_coordinates caps i).2 ((r i).val : ℤ))
    convert hprod using 1
    funext x
    by_cases he : tag x = r
    · have hi (i : ι) : ((x i).val : ℤ) ≡ ((r i).val : ℤ) [ZMOD (2 : ℤ)^u] :=
        (congr_residue_iff _ _ _).mpr (congrFun he i)
      simp [flag, he, hi]
    · obtain ⟨i,hi⟩ : ∃ i, tag x i ≠ r i := by
        by_contra! hh
        exact he (funext hh)
      have hbad : ¬ ((x i).val : ℤ) ≡ ((r i).val : ℤ) [ZMOD (2 : ℤ)^u] :=
        fun h => hi ((congr_residue_iff _ _ _).mp h)
      simp only [flag, if_neg he]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hbad)).symm
  choose P hP using hf
  let value (r : ι → Fin (2^u)) (x : Box side) : ℤ :=
    MvPolynomial.eval (fun i => ((x i).val : ℤ)/2^u) (P r)
  have hv (r : ι → Fin (2^u)) : Ready side caps (value r) :=
    rmvpoly (fun i x => ((x i).val : ℤ)/2^u) (fun i => (schedule_coordinates caps i).1) (P r)
  have hg := (rsum Finset.univ (fun r x => flag r x * value r x)
    (fun r _ => rmul (flagReady r) (hv r))) w
  convert hg using 1
  funext x
  simp only [flag, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact (hP (tag x) x (fun _ => (congr_residue_iff _ _ _).mpr rfl)).symm

theorem local_staged [Fintype ι] [DecidableEq ι] {caps : List ℕ} {w : ℕ}
    {f : Box side → Word w} (hf : Local (depthOfSchedule caps) w f) : Staged side caps w f :=
  staged_of_canonical (maximal_class_program hf)

/-- Complete finite-box, arbitrary-phase normal form, in both directions. -/
theorem staged_iff_local [Fintype ι] [DecidableEq ι] (caps : List ℕ) (w : ℕ)
    (f : Box side → Word w) :
    Staged side caps w f ↔ Local (depthOfSchedule caps) w f :=
  ⟨staged_local, local_staged⟩

/-- Exact canonical-cell version, with no subsidiary hypotheses on the table. -/
theorem staged_iff_canonical [Fintype ι] [DecidableEq ι] (caps : List ℕ) (w : ℕ)
    (f : Box side → Word w) :
    Staged side caps w f ↔ CanonicalLocal (depthOfSchedule caps) w f :=
  ⟨fun h => maximal_class_program (staged_local h), staged_of_canonical⟩

#print axioms staged_iff_canonical
#print axioms local_staged
#print axioms staged_iff_local
#print axioms staged_local
#print axioms ready_fermat_feature
#print axioms stage_class_flag
#print axioms stage_floor_div
#print axioms schedule_coordinates

end Paper7.FinitePrecision
