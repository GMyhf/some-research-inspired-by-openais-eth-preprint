import Paper7.SampleCurvePrice
import Paper7.FinitePrecisionPromiseConductor
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-! Exact interpolation on the given scalar nodes. A Vandermonde expansion at the
least node reduces each positive binomial index before the next divided difference. -/

namespace Paper7.SampleCurve

open Finset Polynomial
open TruncatedProbeMenu (Base)
open scoped BigOperators

private theorem expand (y t m : ℕ) : (t+y).choose m = t.choose m +
    ∑ j : Fin m, y.choose (j.val+1) * t.choose (m-(j.val+1)) := by
  rw [Nat.add_comm t y,Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => y.choose i * t.choose j),Finset.sum_range_succ']
  simp only [Nat.choose_zero_right,one_mul,Nat.sub_zero,add_comm _ (t.choose m)]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun j => y.choose (j+1) * t.choose (m-(j+1))) m).symm

private theorem ratio {i t d : ℕ} (hi : 0 < i) (h : i.factorization 2 + t ≤ d) :
    ∃c : Base, (i : Base) * c * 2^t = 2^d := by
  obtain ⟨u,hu⟩ := PromisePrecision.remove_odd_factor (i : ℤ) (by exact_mod_cast hi.ne')
  simp only [Int.cast_natCast,Int.natAbs_natCast] at hu
  refine ⟨u * 2^(d-(i.factorization 2+t)), ?_⟩
  rw [← mul_assoc,hu,← pow_add,← pow_add]
  congr 1
  omega

private theorem shifted_term (y j t d : ℕ) (hy : 0 < y) (c : Base)
    (hc : ((j+1 : ℕ) : Base) * c * 2^t = 2^d) :
    (y : Base) * (c * (2^t * ((y-1).choose j : Base))) =
      2^d * (y.choose (j+1) : Base) := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
  have e : ((z+1 : ℕ) : Base) * (z.choose j : Base) =
      ((z+1).choose (j+1) : Base) * ((j+1 : ℕ) : Base) := by
    exact (Nat.cast_mul _ _).symm.trans ((congrArg (fun n : ℕ => (n : Base)) (Nat.succ_mul_choose_eq z j)).trans (Nat.cast_mul _ _))
  simp only [Nat.succ_sub_one]
  calc
    _ = (((z+1 : ℕ) : Base) * (z.choose j : Base)) * (c * 2^t) := by ring
    _ = _ := by rw [e,← hc];ring

/-- At every finite nonempty measured set of at most k+1 points the scaled binomial
has an exact polynomial representative in the odd localization, before word reduction. -/
theorem interpolate (B k : ℕ) : ∀ (S : Finset ℕ) (b m : ℕ), S.card ≤ k+1 →
    (∀ x ∈ S, b ≤ x) → m ≤ B →
    ∃ P : Polynomial Base, ∀x ∈ S, P.eval (x:Base) = 2^(price B m k) * ((x-b).choose m : Base) := by
  classical
  induction k with
  | zero =>
    intro S b m hn _ _
    by_cases hs : S.Nonempty
    · obtain ⟨a,ha⟩ := hs
      refine ⟨C (((a-b).choose m : ℕ) : Base), fun x hx => ?_⟩
      rw [(card_le_one.mp hn) x hx a ha]
      simp
    · exact ⟨0, fun x hx => (hs ⟨x,hx⟩).elim⟩
  | succ k ih =>
    intro S b m hn hb hm
    by_cases hs : S.Nonempty
    · let a := S.min' hs
      have ha : a ∈ S := S.min'_mem hs
      have hba := hb a ha
      let T := S.erase a
      have hT : T.card ≤ k+1 := by
        rw [show T.card=S.card-1 from card_erase_of_mem ha]
        omega
      have ht (x : ℕ) (hx : x ∈ T) : a+1 ≤ x := by
        have hxt := mem_erase.mp hx
        have ham := S.min'_le x hxt.2
        change a ≤ x at ham
        omega
      let d := price B m (k+1)
      let t (j : Fin m) := price B j.val k
      have hpoly (j : Fin m) := ih T (a+1) j.val hT ht (j.isLt.le.trans hm)
      choose P hP using hpoly
      have hratio (j : Fin m) : ∃ c : Base, ((j.val+1 : ℕ) : Base)*c*2^(t j)=2^d := by
        apply ratio (Nat.succ_pos _)
        simpa only [Nat.add_sub_cancel,t,d] using
          (step (k:=k) (i:=j.val+1) (Nat.succ_pos _) j.isLt hm)
      choose c hc using hratio
      let A : Polynomial Base := C (2^d * ((a-b).choose m : Base))
      let H : Polynomial Base := ∑ j : Fin m, C (((a-b).choose (m-(j.val+1)) : Base) * c j) * P j
      refine ⟨A + (X-C (a:Base))*H, fun x hx => ?_⟩
      by_cases he : x=a
      · subst x;simp [A,d]
      · have hxt : x ∈ T := mem_erase.mpr ⟨he,hx⟩
        have hax := ht x hxt
        have hsx : x-b=(a-b)+(x-a) := by omega
        have hy : 0 < x-a := by omega
        have hsub : x-(a+1)=(x-a)-1 := by omega
        have heval (j : Fin m) := hP j x hxt
        have eqn := congrArg (fun n : ℕ => (n : Base)) (expand (x-a) (a-b) m)
        push_cast at eqn
        rw [hsx,eqn,mul_add,Finset.mul_sum]
        simp only [eval_add,eval_mul,eval_sub,eval_C,eval_X,A,eval_finset_sum]
        have hdif : (x:Base)-(a:Base)=((x-a : ℕ):Base) := (Nat.cast_sub (by omega : a≤x)).symm
        rw [hdif,Finset.mul_sum]
        apply congrArg₂ (·+·) rfl
        apply sum_congr rfl
        intro j _
        rw [heval,hsub]
        have et := shifted_term (x-a) j.val (t j) d hy (c j) (hc j)
        change _ = 2^d * _
        linear_combination ((a-b).choose (m-(j.val+1)) : Base) * et
    · exact ⟨0, fun x hx => (hs ⟨x,hx⟩).elim⟩

#print axioms interpolate

end Paper7.SampleCurve
