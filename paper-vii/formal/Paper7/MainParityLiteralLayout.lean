import Paper7.MainParityLiteralFailure
import Paper7.MainLayoutScope
import Paper7.MainLayoutParameters

/-! The literal discrepancy has the source's neutral factors, actual
incidences and eventually all of the original integer layout tests. -/

namespace Paper7.MainParity.LiteralFailure
open scoped BigOperators Polynomial
open Polynomial Filter

abbrev Incidence (n : ℕ) := Bool ⊕ Fin (n+2)
abbrev Factor (n : ℕ) := Unit ⊕ Fin (n+2)

def target (n : ℕ) : Incidence n → Fin (n+2)
  | .inl false => first n
  | .inl true => second n
  | .inr v => v

def owner (n : ℕ) : Incidence n → Factor n
  | .inl _ => .inl ()
  | .inr v => .inr v

noncomputable def factor (d n : ℕ) (x : Fin (n+2) → Bool) : Factor n → ℤ[X]
  | .inl u => track d (row n x u)
  | .inr _ => 1

theorem neutral_product (d n : ℕ) (x : Fin (n+2) → Bool) :
    (∏i,factor d n x i)=track d (row n x ()) := by
  rw [Fintype.prod_sum_type]
  simp [factor]

theorem declared_incidence (n : ℕ) :
    Fintype.card (Incidence n)=n+4 ∧ Fintype.card (Factor n)=n+3 := by
  simp [Incidence,Factor]; omega

theorem variable_bound (n : ℕ) (v : Fin (n+2)) :
    Fintype.card {i : Incidence n // target n i=v}≤2 := by
  classical
  let code : {i : Incidence n // target n i=v} → Bool :=
    fun i => Sum.elim (fun _ => false) (fun _ => true) i.val
  have injective : Function.Injective code := by
    rintro ⟨a,ha⟩ ⟨b,hb⟩ eq
    apply Subtype.ext
    rcases a with a|a <;> rcases b with b|b
    · cases a <;> cases b
      · rfl
      · exact False.elim (distinct n (ha.trans hb.symm))
      · exact False.elim (distinct n (hb.trans ha.symm))
      · rfl
    · simp [code] at eq
    · simp [code] at eq
    · exact congrArg Sum.inr (ha.trans hb.symm)
  simpa only [Fintype.card_bool] using Fintype.card_le_of_injective code injective

theorem factor_bound (n : ℕ) (f : Factor n) :
    Fintype.card {i : Incidence n // owner n i=f}≤2 := by
  classical
  let code : {i : Incidence n // owner n i=f} → Bool :=
    fun i => Sum.elim id (fun _ => false) i.val
  have injective : Function.Injective code := by
    rintro ⟨a,ha⟩ ⟨b,hb⟩ eq
    apply Subtype.ext
    rcases a with a|a <;> rcases b with b|b
    · exact congrArg Sum.inl eq
    · have bad := ha.trans hb.symm; simp [owner] at bad
    · have bad := ha.trans hb.symm; simp [owner] at bad
    · have same : (Sum.inr a : Factor n)=Sum.inr b := ha.trans hb.symm
      exact congrArg Sum.inr (Sum.inr.inj same)
  simpa only [Fintype.card_bool] using Fintype.card_le_of_injective code injective

def Feasible (n : ℕ) : Prop :=
  let L := Nat.clog 2 (n+2)
  let ν := Nat.clog 2 L
  let r := MainLayout.groups L ν
  let Q := MainLayout.timeNodes L ν
  let R := MainLayout.band 1 L
  let lo := MainLayout.lowerEnd Q r R
  2≤r ∧ 32≤R ∧ 6*R≤Q ∧ lo+(R-1)≤Q ∧ (r*r)^Q≤2^(L/128) ∧
    8*((r*r)^Q)^2≤n+4 ∧ 2*Q*r^2≤n+2 ∧
    2*r^2*L*MainLayout.binomialTail Q r lo (R-1)≤(r*r)^Q

theorem source_parameters : ∀ᶠ n : ℕ in atTop, Feasible n := by
  obtain ⟨N,valid⟩ := eventually_atTop.mp (MainLayout.eventual_layout_tests 1)
  refine eventually_atTop.mpr ⟨N+4,fun n large => ?_⟩
  have log : 2≤Nat.clog 2 (n+2) := by
    by_contra! small
    have enough := Nat.le_pow_clog (by decide : 1<2) (n+2)
    have upper := Nat.pow_le_pow_right (by decide : 1≤2)
      (show Nat.clog 2 (n+2)≤1 by omega)
    norm_num at upper
    omega
  have h := valid (n+2) (by omega) (n+4) 2 2 (by omega)
    (by simpa only [pow_one] using log) (by simpa only [pow_one] using log)
  simpa only [Feasible,show 2*(2+2)=8 from rfl] using h

/-- The degree-one scopes, the degree-two real test scope, and every
unused declaration meet the original packing lemma on the same sizes. -/
theorem layout_exists (n : ℕ) (ok : Feasible n) :
    let L := Nat.clog 2 (n+2)
    let ν := Nat.clog 2 L
    let r := MainLayout.groups L ν
    let Q := MainLayout.timeNodes L ν
    ∃h : ℕ, ∃P : MainLayout.Packing (Fin Q) (Fin r) (Fin (n+2))
      (Incidence n) (Factor n) (Fin h) (target n) (owner n),
      h*(r*r)^Q≤2*(n+4) ∧ ∀t g,r*P.size t g≤2*(n+2) := by
  classical
  dsimp only
  let L := Nat.clog 2 (n+2)
  let ν := Nat.clog 2 L
  let r := MainLayout.groups L ν
  let Q := MainLayout.timeNodes L ν
  let R := MainLayout.band 1 L
  change 2≤r ∧ 32≤R ∧ 6*R≤Q ∧ _ at ok
  letI : NeZero r := ⟨by omega⟩
  letI : NeZero Q := ⟨by omega⟩
  have card : Fintype.card (MainLayout.Label (Fin Q) (Fin r))=(r*r)^Q := by
    simp [MainLayout.Label]
  have bins : 2*(2+2)*(Fintype.card (MainLayout.Label (Fin Q) (Fin r)))^2≤
      Fintype.card (Incidence n) := by
    rw [card,(declared_incidence n).1]
    exact ok.2.2.2.2.2.1
  obtain ⟨a,d,_,cap,small⟩ := MainLayout.balanced_labels
    (T:=Fin Q) (A:=Fin r) (target n) (owner n) 2 2 (by decide)
    (variable_bound n) (factor_bound n) bins
    (by simpa only [Fintype.card_fin] using ok.2.2.2.2.2.2.1)
  let h := 2*(n+4)/Fintype.card (MainLayout.Label (Fin Q) (Fin r))
  have enough (u : MainLayout.Label (Fin Q) (Fin r)) :
      MainLayout.multiplicity (target n) (owner n) a d u≤h := by
    apply (Nat.le_div_iff_mul_le Fintype.card_pos).mpr
    simpa only [(declared_incidence n).1,Nat.mul_comm] using cap u
  refine ⟨h,MainLayout.fromLabels (target n) (owner n) a d h enough,?_,fun t g => ?_⟩
  · rw [←card]
    exact Nat.div_mul_le_self _ _
  · simpa only [MainLayout.Packing.size,MainLayout.fromLabels,
      MainLayout.Packing.Location,Fintype.card_fin] using small t g

theorem neutral_coefficient (d n : ℕ) :
    MvPolynomial.coeff (MainMarks.exponent (sample n))
      (MainMarks.formal (fun x : Fin (n+2)→Bool => x)
        (fun x => retain (d+1) (∏i,factor d n x i)))=(printed d).eval 2 := by
  simp only [neutral_product]
  rw [MainMarks.named_coeff]
  simp only [Finset.filter_eq',Finset.mem_univ,if_true,Finset.sum_singleton,actual_count]
  exact retain_track d 2


/-- The original occurrence prepass selects no high-occurrence bit in
this family; its branch still has all n+2 declared variables. -/
def highCutoff (n : ℕ) := ((n+4+(n+2)-1)/(n+2))*MainLayout.sqrtCeil (Nat.clog 2 (n+2))

theorem cutoff_two (n : ℕ) : 2≤highCutoff n := by
  have ratio : 2≤(n+4+(n+2)-1)/(n+2) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<n+2)).mpr
    omega
  have log : 0<Nat.clog 2 (n+2) := Nat.clog_pos (by decide) (by omega)
  have square := (MainLayout.sqrtCeil_bounds (Nat.clog 2 (n+2))).1
  have root : 0<MainLayout.sqrtCeil (Nat.clog 2 (n+2)) := by
    by_contra! bad
    have zero : MainLayout.sqrtCeil (Nat.clog 2 (n+2))=0 := by omega
    rw [zero] at square
    norm_num at square
    omega
  exact ratio.trans (Nat.le_mul_of_pos_right _ root)

theorem no_high_occurrence (n : ℕ) (v : Fin (n+2)) :
    ¬highCutoff n<Fintype.card {i : Incidence n // target n i=v} :=
  Nat.not_lt_of_ge ((variable_bound n v).trans (cutoff_two n))

/-- All sufficiently large even instances simultaneously satisfy the
source layout tests and have the incorrect characteristic-zero coefficient
in their actual neutral-factor tracked product. -/
theorem asymptotic_literal_failure : ∀ᶠ n : ℕ in atTop, Even (n+2) →
    Feasible n ∧
    MvPolynomial.coeff (MainMarks.exponent (sample n))
      (MainMarks.formal (fun x : Fin (n+2)→Bool => x)
        (fun x => retain (n+3) (∏i,factor (n+2) n x i)))<0 ∧
    MvPolynomial.coeff (MainMarks.exponent (sample n))
      (MainMarks.formal (fun x : Fin (n+2)→Bool => x) (MainMarks.accepts (row n)))=1 := by
  filter_upwards [source_parameters] with n ok even
  refine ⟨ok,?_,exact_coefficient n⟩
  change MvPolynomial.coeff (MainMarks.exponent (sample n))
    (MainMarks.formal _ (fun x => retain ((n+2)+1) (∏i,factor (n+2) n x i)))<0
  rw [neutral_coefficient]
  exact (printed_two_negative (n+2) even).2

end Paper7.MainParity.LiteralFailure
#print axioms Paper7.MainParity.LiteralFailure.source_parameters
#print axioms Paper7.MainParity.LiteralFailure.layout_exists
#print axioms Paper7.MainParity.LiteralFailure.neutral_coefficient

#print axioms Paper7.MainParity.LiteralFailure.asymptotic_literal_failure
