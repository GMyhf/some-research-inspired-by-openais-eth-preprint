import Paper7.HomogeneousCompilation
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finsupp.Fintype

/-! A syntactic certificate on the actual shared arithmetic program.  A label
records blocks that occur in every supported monomial.  Addition intersects,
multiplication unions, and cancellation is allowed. -/

namespace Paper7.BlockCover

open scoped BigOperators Pointwise
open MvPolynomial SharedCircuit

variable {B R : Type*} [Fintype B] [DecidableEq B] [CommRing R]

abbrev Vars (B : Type*) := B × Bool

def mass (d : Vars B →₀ ℕ) (i : B) : ℕ := d (i,false)+d (i,true)

def Covers (S : Finset B) (P : MvPolynomial (Vars B) R) : Prop :=
  ∀ d ∈ P.support, ∀ i ∈ S, 0 < mass d i

omit [Fintype B] [DecidableEq B] in
theorem Covers.mono {S T : Finset B} {P : MvPolynomial (Vars B) R}
    (h : Covers S P) (hTS : T ⊆ S) : Covers T P :=
  fun d hd i hi => h d hd i (hTS hi)

omit [Fintype B] [DecidableEq B] in
theorem covers_empty (P : MvPolynomial (Vars B) R) : Covers ∅ P := by
  simp [Covers]

omit [Fintype B] in
theorem covers_variable (i : Vars B) : Covers {i.1} (X i : MvPolynomial (Vars B) R) := by
  classical
  intro d hd j hj
  have he : d = Finsupp.single i 1 := by
    by_contra hn
    simp [MvPolynomial.mem_support_iff,coeff_X',Ne.symm hn] at hd
  subst d
  have hj' : j=i.1 := by simpa using hj
  subst j
  rcases i with ⟨i,b⟩
  cases b <;> simp [mass]

omit [Fintype B] in
theorem Covers.add {S T : Finset B} {P Q : MvPolynomial (Vars B) R}
    (hP : Covers S P) (hQ : Covers T Q) : Covers (S ∩ T) (P+Q) := by
  intro d hd i hi
  rcases Finset.mem_inter.mp hi with ⟨hiS,hiT⟩
  have hn : coeff d P ≠ 0 ∨ coeff d Q ≠ 0 := by
    by_contra hn
    push_neg at hn
    simp [MvPolynomial.mem_support_iff,hn.1,hn.2] at hd
  exact hn.elim (fun h => hP d (mem_support_iff.mpr h) i hiS)
    (fun h => hQ d (mem_support_iff.mpr h) i hiT)

omit [Fintype B] in
theorem Covers.sub {S T : Finset B} {P Q : MvPolynomial (Vars B) R}
    (hP : Covers S P) (hQ : Covers T Q) : Covers (S ∩ T) (P-Q) := by
  intro d hd i hi
  rcases Finset.mem_inter.mp hi with ⟨hiS,hiT⟩
  have hn : coeff d P ≠ 0 ∨ coeff d Q ≠ 0 := by
    by_contra hn
    push_neg at hn
    simp [MvPolynomial.mem_support_iff,hn.1,hn.2] at hd
  exact hn.elim (fun h => hP d (mem_support_iff.mpr h) i hiS)
    (fun h => hQ d (mem_support_iff.mpr h) i hiT)

omit [Fintype B] in
theorem Covers.mul {S T : Finset B} {P Q : MvPolynomial (Vars B) R}
    (hP : Covers S P) (hQ : Covers T Q) : Covers (S ∪ T) (P*Q) := by
  intro d hd i hi
  rcases Finset.mem_add.mp (MvPolynomial.support_mul P Q hd) with ⟨a,ha,b,hb,hab⟩
  subst d
  have hm : mass (a+b) i = mass a i + mass b i := by
    simp [mass]; omega
  rw [hm]
  rcases Finset.mem_union.mp hi with hi | hi
  · exact lt_of_lt_of_le (hP a ha i hi) (Nat.le_add_right _ _)
  · exact lt_of_lt_of_le (hQ b hb i hi) (Nat.le_add_left _ _)

def gateLabel {n : ℕ} (g : ArithGate (Vars B) R n) (old : Fin n → Finset B) : Finset B :=
  match g with
  | .input i => {i.1}
  | .constant _ => ∅
  | .add i j => old i ∩ old j
  | .sub i j => old i ∩ old j
  | .mul i j => old i ∪ old j
  | .oneMinus _ => ∅

def labels {n : ℕ} (p : Program (ArithGate (Vars B) R) n) : Fin n → Finset B :=
  p.run gateLabel

omit [Fintype B] in
theorem labels_sound {n : ℕ} (p : Program (ArithGate (Vars B) R) n) (j : Fin n) :
    Covers (labels p j) (p.formal.values X j) := by
  induction p with
  | empty => exact Fin.elim0 j
  | push p g ih =>
    refine Fin.cases ?_ (fun i => ih i) j
    cases g with
    | input i => exact covers_variable i
    | constant c => exact covers_empty _
    | add a b => exact (ih a).add (ih b)
    | sub a b => exact (ih a).sub (ih b)
    | mul a b => exact (ih a).mul (ih b)
    | oneMinus a => exact covers_empty _

omit [DecidableEq B] in
theorem degree_mass (d : Vars B →₀ ℕ) : d.degree = ∑ i, mass d i := by
  rw [Finsupp.degree_eq_sum,Fintype.sum_prod_type]
  simp [mass,add_comm]

omit [DecidableEq B] in
theorem Covers.degree_lower {P : MvPolynomial (Vars B) R} (h : Covers Finset.univ P)
    {d : Vars B →₀ ℕ} (hd : d ∈ P.support) : Fintype.card B ≤ d.degree := by
  rw [degree_mass]
  calc
    Fintype.card B = ∑ _ : B, 1 := by simp
    _ ≤ ∑ i : B, mass d i := Finset.sum_le_sum (fun i _ => h d hd i (Finset.mem_univ _))

omit [Fintype B] [DecidableEq B] in
theorem Covers.component {S : Finset B} {P : MvPolynomial (Vars B) R}
    (h : Covers S P) (k : ℕ) : Covers S (homogeneousComponent k P) := by
  intro d hd i hi
  have hp : d ∈ P.support := by
    rw [mem_support_iff,coeff_homogeneousComponent] at hd
    split_ifs at hd with hk
    · exact mem_support_iff.mpr hd
    · exact False.elim (hd rfl)
  exact h d hp i hi

omit [DecidableEq B] in
theorem Covers.low_component_zero {P : MvPolynomial (Vars B) R}
    (h : Covers Finset.univ P) {k : ℕ} (hk : k < Fintype.card B) :
    homogeneousComponent k P = 0 := by
  ext d
  rw [coeff_homogeneousComponent,coeff_zero]
  split_ifs with hd
  · by_contra hn
    have hh := h.degree_lower (mem_support_iff.mpr hn)
    omega
  · rfl

noncomputable def exponent (z : B → Bool) : Vars B →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun ib => if ib.2=z ib.1 then 1 else 0)

omit [DecidableEq B] in
@[simp] theorem exponent_apply (z : B → Bool) (i : B) (b : Bool) :
    exponent z (i,b) = if b=z i then 1 else 0 := by
  simp [exponent]

omit [DecidableEq B] in
theorem exponent_mass (z : B → Bool) (i : B) : mass (exponent z) i = 1 := by
  cases h : z i <;> simp [mass,h]

omit [DecidableEq B] in
theorem exponent_degree (z : B → Bool) : (exponent z).degree = Fintype.card B := by
  simp [degree_mass,exponent_mass]

omit [DecidableEq B] in
theorem exponent_injective : Function.Injective (exponent (B := B)) := by
  intro z w h
  funext i
  have hh := congrArg (fun e => e (i,z i)) h
  simpa using hh

omit [DecidableEq B] in
theorem exponent_exists {d : Vars B →₀ ℕ}
    (hc : ∀ i, 0 < mass d i) (hd : d.degree = Fintype.card B) :
    ∃ z : B → Bool, d=exponent z := by
  classical
  have hm (i : B) : mass d i = 1 := by
    have hs : (∑ j : B, mass d j)=∑ _ : B, 1 := by simpa [← degree_mass] using hd
    exact ((Finset.sum_eq_sum_iff_of_le (fun j _ => hc j)).mp hs.symm i (Finset.mem_univ _)).symm
  let z : B → Bool := fun i => decide (d (i,true)=1)
  refine ⟨z,?_⟩
  ext ⟨i,b⟩
  have h := hm i
  dsimp [mass] at h
  cases b <;> by_cases ht : d (i,true)=1 <;> simp [z,ht] <;> omega

def pin (z : B → Bool) (ib : Vars B) : R := if ib.2=z ib.1 then 1 else 0

omit [DecidableEq B] in
theorem monomial_exponent (z : B → Bool) (a : R) :
    monomial (exponent z) a = C a * ∏ i : B, X (i,z i) := by
  classical
  rw [monomial_eq,Finsupp.prod_fintype]
  · rw [Fintype.prod_prod_type]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    cases h : z i <;> simp [h]
  · intro i; simp

omit [DecidableEq B] in
theorem pin_monomial (z w : B → Bool) (a : R) :
    eval (pin z) (monomial (exponent w) a) = if w=z then a else 0 := by
  classical
  rw [monomial_exponent,map_mul,eval_C,map_prod]
  simp only [eval_X,pin]
  by_cases hw : w=z
  · subst w; simp
  · rw [if_neg hw]
    obtain ⟨i,hi⟩ : ∃ i, w i≠z i := by simpa [funext_iff] using hw
    have hz : (∏ i : B, if w i=z i then (1:R) else 0)=0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    rw [hz,mul_zero]

theorem covered_homogeneous_expansion (P : MvPolynomial (Vars B) R)
    (hc : Covers Finset.univ P) (hP : P.IsHomogeneous (Fintype.card B)) :
    P = ∑ z : B → Bool, monomial (exponent z) (coeff (exponent z) P) := by
  classical
  ext d
  rw [coeff_sum]
  by_cases he : ∃ z : B → Bool, d=exponent z
  · obtain ⟨z,rfl⟩ := he
    simp only [coeff_monomial]
    simpa only [exponent_injective.eq_iff,Finset.mem_univ,ite_true] using
      (Finset.sum_ite_eq' (Finset.univ : Finset (B → Bool)) z
        (fun w => coeff (exponent w) P)).symm
  · have hz : coeff d P=0 := by
      by_contra hn
      have hd : d.degree=Fintype.card B := by
        simpa only [Finsupp.degree_eq_weight_one] using hP hn
      exact he (exponent_exists (fun i => hc d (mem_support_iff.mpr hn) i (Finset.mem_univ _)) hd)
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro z _
    rw [coeff_monomial,if_neg (show exponent z ≠ d from fun hh => he ⟨z,hh.symm⟩)]

theorem covered_homogeneous_pin_expansion (P : MvPolynomial (Vars B) R)
    (hc : Covers Finset.univ P) (hP : P.IsHomogeneous (Fintype.card B)) :
    P = ∑ z : B → Bool, C (eval (pin z) P) * ∏ i : B, X (i,z i) := by
  classical
  have hv (z : B → Bool) : eval (pin z) P = coeff (exponent z) P := by
    conv_lhs => rw [covered_homogeneous_expansion P hc hP]
    simp [map_sum,pin_monomial]
  simpa only [hv,← monomial_exponent] using covered_homogeneous_expansion P hc hP

#print axioms labels_sound
#print axioms Covers.degree_lower
#print axioms Covers.low_component_zero
#print axioms covered_homogeneous_pin_expansion

end Paper7.BlockCover
