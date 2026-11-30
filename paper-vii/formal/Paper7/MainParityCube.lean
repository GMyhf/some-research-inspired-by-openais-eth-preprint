import Paper7.MainDifferences
import Paper7.MainParityExact
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

/-! Every exact rational polynomial for parity on a Boolean row has total
degree at least the number of distinct input coordinates. No multilinearity
is assumed of the competitor. -/

namespace Paper7.MainCubeParity
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

def value (A : Finset V) : ℚ := (1+(-1:ℚ)^A.card)/2

omit [Fintype V] in
theorem signed_constant (s : Finset V) (nonempty : s.Nonempty) :
    ∑ D∈s.powerset, (-1:ℚ)^D.card=0 := by
  have h := Finset.prod_add (fun _ : V => (-1:ℚ)) (fun _ : V => (1:ℚ)) s
  simpa [nonempty.ne_empty] using h.symm

omit [Fintype V] in
theorem top_diff (s : Finset V) (nonempty : s.Nonempty) :
    MainDifferences.diff s value=(-2:ℚ)^s.card/2 := by
  have term (D : Finset V) (hd : D∈s.powerset) :
      (-1:ℚ)^D.card * value (s \ D)=((-1:ℚ)^D.card+(-1:ℚ)^s.card)/2 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hd)
    unfold value
    rw [← h,pow_add]
    ring
  unfold MainDifferences.diff
  calc
    _ = ∑ D∈s.powerset, ((-1:ℚ)^D.card+(-1:ℚ)^s.card)/2 := Finset.sum_congr rfl term
    _ = _ := by
      rw [← Finset.sum_div,Finset.sum_add_distrib,signed_constant s nonempty]
      simp [← mul_pow]

theorem row_degree (p : MvPolynomial V ℚ)
    (accepts : ∀A, MvPolynomial.eval (MainDifferences.point A) p=value A) :
    Fintype.card V≤p.totalDegree := by
  classical
  by_contra! wrong
  let s : Finset V := Finset.univ
  have nz : s.Nonempty := Finset.card_pos.mp (by change 0<Finset.univ.card; rw [Finset.card_univ]; omega)
  have no (m : V→₀ℕ) (hm : m∈p.support) : m.support≠s := by
    intro he
    have hh := MainDifferences.card_support_le_degree p hm
    rw [he,show s.card=Fintype.card V from Finset.card_univ] at hh
    omega
  have dd := MainDifferences.diff_coefficient s p
  simp only [accepts] at dd
  rw [top_diff s nz] at dd
  have emptySum : (∑ m∈p.support, if m.support=s then MvPolynomial.coeff m p else 0)=0 :=
    Finset.sum_eq_zero (fun m hm => if_neg (no m hm))
  rw [emptySum] at dd
  exact (div_ne_zero (pow_ne_zero _ (by norm_num)) (by norm_num)) dd

end Paper7.MainCubeParity

#print axioms Paper7.MainCubeParity.top_diff
#print axioms Paper7.MainCubeParity.row_degree
