import Paper7.AlgebraDvrDigits
import Mathlib.Data.Nat.Log

/-! Selector information, independently encoded field elements and what is
lost by truncating a visible sharp-grid cell to its first b digits. -/
namespace Paper7.EscapeSparse

theorem code_width {I:Type*} [Fintype I] {w:ℕ} (code:I→Fin w→Bool) (exact_:Function.Injective code):
    Fintype.card I≤2^w ∧ Nat.clog 2 (Fintype.card I)≤w:=by
  have h:Fintype.card I≤2^w:=by simpa using Fintype.card_le_of_injective code exact_
  exact ⟨h,(Nat.clog_le_iff_le_pow (by decide)).mpr h⟩

theorem visible {O:Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {π a:O}
    (prime:Irreducible π) (unit_:IsUnit a) (b p:ℕ) (room:b<p):
    Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^b) (π^b*a)=0 ∧
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^p) (π^b*a)≠0:=by
  refine ⟨(SmallBall.word_zero_iff prime b _).mpr (dvd_mul_right ..),?_⟩
  intro eq
  have h:π^p∣π^b*a:=(SmallBall.word_zero_iff prime p _).mp eq
  have e:p=b+(p-b):=by omega
  rw [e,pow_add] at h
  have hd:π^(p-b)∣a:=(mul_dvd_mul_iff_left (pow_ne_zero b prime.ne_zero)).mp h
  exact prime.not_isUnit (isUnit_of_dvd_unit ((dvd_pow_self π (by omega:p-b≠0)).trans hd) unit_)

theorem no_low_zero_test {O:Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {π a:O}
    (prime:Irreducible π) (unit_:IsUnit a) (b p:ℕ) (room:b<p):
    ¬∃test:SmallBall.DVRWord O b→Bool,∀x∈({0,π^b*a}:Set O),
      test (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^b) x)=true ↔
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal O^p) x=0:=by
  rintro ⟨f,good⟩
  obtain ⟨low,high⟩:=visible prime unit_ b p room
  have zero_:=good 0 (by simp)
  have other:=good (π^b*a) (by simp)
  simp only [map_zero,iff_true] at zero_
  exact high (other.mp (low ▸ zero_))

end Paper7.EscapeSparse
#print axioms Paper7.EscapeSparse.code_width
#print axioms Paper7.EscapeSparse.no_low_zero_test
