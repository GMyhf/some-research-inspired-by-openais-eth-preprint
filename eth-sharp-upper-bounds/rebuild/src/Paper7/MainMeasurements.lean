import Paper7.MainMarkedScan
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

/-! Integer measurement alphabets and the kernel argument for actual linear
replacement rows, with the finite Boolean vectors grouped at one node. -/

namespace Paper7.MainMeasurements
open scoped BigOperators
open MainScan

variable {G V : Type} {S : G→Type}
variable [∀g, Fintype (S g)] [∀g, DecidableEq (S g)] [Fintype V] [DecidableEq V]

abbrev Bits (S : G→Type) := (g:G)→Finset (S g)

def splitBits (e : (Σ g,S g)≃V) (A : Finset V) : Bits S :=
  fun g => Finset.univ.filter (fun v => e ⟨g,v⟩∈A)

def joinBits (e : (Σ g,S g)≃V) (x : Bits S) : Finset V :=
  Finset.univ.filter (fun v => (e.symm v).2∈x (e.symm v).1)

omit [∀g, Fintype (S g)] [DecidableEq V] in
@[simp] theorem join_own (e : (Σ g,S g)≃V) (x : Bits S) (g : G) (v : S g) :
    e ⟨g,v⟩∈joinBits e x ↔ v∈x g := by
  simp only [joinBits,Finset.mem_filter,Finset.mem_univ,true_and]
  change (fun w : Σ g,S g => w.2∈x w.1) (e.symm (e ⟨g,v⟩)) ↔ _
  rw [e.symm_apply_apply]

theorem split_join (e : (Σ g,S g)≃V) (x : Bits S) : splitBits e (joinBits e x)=x := by
  funext g
  ext v
  simp [splitBits]

theorem join_split (e : (Σ g,S g)≃V) (A : Finset V) : joinBits e (splitBits e A)=A := by
  ext v
  simp [splitBits,joinBits]

def bitEquiv (e : (Σ g,S g)≃V) : Finset V≃Bits S :=
  ⟨splitBits e,joinBits e,join_split e,split_join e⟩

theorem subset_join (e : (Σ g,S g)≃V) (E : Finset V) (x : Bits S) :
    E⊆joinBits e x ↔ ∀g, splitBits e E g⊆x g := by
  constructor
  · intro hh g v hv
    have h := hh (Finset.mem_filter.mp hv).2
    simpa using h
  · intro hh v hv
    obtain ⟨⟨g,k⟩,rfl⟩ := e.surjective v
    simpa using hh g (show k∈splitBits e E g by simp [splitBits,hv])

variable [Fintype G]

theorem sum_join {R : Type} [AddCommMonoid R] (e : (Σ g,S g)≃V) (x : Bits S) (q : V→R) :
    ∑ v∈joinBits e x, q v = ∑ g, ∑ v∈x g, q (e ⟨g,v⟩) := by
  classical
  let a (v:V) := if v∈joinBits e x then q v else 0
  calc
    _ = ∑ v, a v := by simp [a]
    _ = ∑ w : Σ g,S g, a (e w) := (e.sum_comp a).symm
    _ = _ := by rw [Fintype.sum_sigma]; simp [a]

theorem prod_coordinates {R : Type} [CommMonoid R] (e : (Σ g,S g)≃V) (x : Bits S)
    (w : V→Bool→R) :
    ∏ v, w v (decide (v∈joinBits e x)) =
      ∏ g, ∏ v, w (e ⟨g,v⟩) (decide (v∈x g)) := by
  rw [← e.prod_comp (fun v => w v (decide (v∈joinBits e x))),Fintype.prod_sigma]
  simp

abbrev Bounded (D : ℕ) := Set.Icc (-(D:ℤ)) (D:ℤ)

theorem bounded_card (D : ℕ) : Fintype.card (Bounded D)=2*D+1 := by
  rw [Fintype.card_Icc,Int.card_Icc]
  omega

abbrev Coeff (S : G→Type) (c : G→ℕ) := ∀g, Fin (c g)→S g→ℤ

def RowNorm (C : Coeff S c) (D : ℕ) := ∀g j, ∑ v, |C g j v|≤(D:ℤ)

def measure (C : Coeff S c) (D : ℕ) (h : RowNorm C D) (g : G) (x : Finset (S g)) (j : Fin (c g)) :
    Bounded D :=
  ⟨∑ v∈x, C g j v, abs_le.mp ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ x) (fun v _ _ => abs_nonneg (C g j v))).trans (h g j)))⟩

theorem measurement_card [DecidableEq G] (D : ℕ) (c : G→ℕ) :
    Fintype.card ((g:G)→Fin (c g)→Bounded D)=(2*D+1)^(∑ g, c g) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_pi_const,bounded_card,Finset.prod_pow_eq_pow_sum]

theorem vector_visits [DecidableEq G] {R : Type} [CommSemiring R] (C : Coeff S c) (D : ℕ) (h : RowNorm C D)
    (order : ∀g, Enumeration (Finset (S g))) (allowed : ∀g, Finset (Finset (S g)))
    (f : G→Bits S→R) :
    ∑ y, (tupleScan order (measure C D h) allowed f y).2≤
      (2*D+1)^(∑g,c g)*(2*∑g, 2^Fintype.card (S g)) := by
  have z := scan_cost order (measure C D h) allowed f
  simpa only [Words,measurement_card,Fintype.card_finset] using z

def dot {P : Type} [Fintype P] (a x : P→ℚ) := ∑ v, a v*x v

def characteristic {P : Type} [DecidableEq P] (x : Finset P) (v : P) : ℚ := if v∈x then 1 else 0

theorem dot_bits {P : Type} [Fintype P] [DecidableEq P] (a : P→ℚ) (x : Finset P) :
    dot a (characteristic x)=∑ v∈x, a v := by
  simp [dot,characteristic,mul_ite]

theorem dot_sub {P : Type} [Fintype P] (a x y : P→ℚ) :
    dot a (fun v => x v-y v)=dot a x-dot a y := by simp [dot,mul_sub,Finset.sum_sub_distrib]

/-- The source's rational kernel condition, separately on every foreign group. -/
def RowKernel (e : (Σ g,S g)≃V) (C : Coeff S c) (g : G) (row : V→ℚ) :=
  ∀h, h≠g → ∀ξ : S h→ℚ, (∀j, dot (fun v => (C h j v:ℚ)) ξ=0) →
      dot (fun v => row (e ⟨h,v⟩)) ξ=0

theorem base_stable (e : (Σ g,S g)≃V) (C : Coeff S c) (D : ℕ) (hn : RowNorm C D)
    (g : G) (row : V→ℚ) (hk : RowKernel e C g row) (x y : Bits S)
    (own : x g=y g) (tags : ∀h,measure C D hn h (x h)=measure C D hn h (y h)) :
    ∑ v∈joinBits e x, row v = ∑ v∈joinBits e y, row v := by
  rw [sum_join,sum_join]
  apply Finset.sum_congr rfl
  intro h _
  by_cases he : h=g
  · subst h; rw [own]
  · have diff := hk h he (fun v => characteristic (x h) v-characteristic (y h) v) (by
      intro j
      rw [dot_sub,dot_bits,dot_bits,sub_eq_zero]
      have hz : (∑ v∈x h, C h j v) = ∑ v∈y h, C h j v :=
        congrArg Subtype.val (congrFun (tags h) j)
      exact_mod_cast hz)
    rwa [dot_sub,dot_bits,dot_bits,sub_eq_zero] at diff

end Paper7.MainMeasurements

#print axioms Paper7.MainMeasurements.base_stable
#print axioms Paper7.MainMeasurements.vector_visits
