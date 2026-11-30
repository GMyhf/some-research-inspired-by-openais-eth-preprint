import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq

/-! An explicit polynomial bound for a separating prime.  Bound the
central binomial's prime powers, then isolate the whole set of exponents
with a single prime outside their nonzero pair differences. -/

namespace Paper7.NormalBarrier.Isolation
open scoped BigOperators

def primes (X:ℕ) := (Finset.range (X+1)).filter Nat.Prime

def cap (J:ℕ) := 16*(J+2)^2

theorem primorial_lower (J:ℕ) : 2^J<∏p∈primes (cap J),p := by
  let j := J+2
  let n := 8*j^2
  let L := 4+2*j
  have capEq : cap J=2*n := by dsimp [cap,n,j]; ring
  have nbig : 4≤n := by dsimp [n,j]; nlinarith [Nat.one_le_pow 2 (J+2) (by omega)]
  have jpow : j≤2^j := (Nat.lt_two_pow_self).le
  have cost : 2*n≤2^L := by
    have sq := Nat.mul_le_mul jpow jpow
    change 2*(8*j^2)≤2^(4+2*j)
    rw [pow_add, two_mul j, pow_add]
    norm_num
    nlinarith
  have exponents (p:ℕ) (hp:p.Prime) : (Nat.centralBinom n).factorization p≤L := by
    have bound := Nat.pow_factorization_choose_le (p := p) (k := n) (n := 2*n) (by omega)
    change p^(Nat.centralBinom n).factorization p≤2*n at bound
    have pow_le := (Nat.pow_le_pow_left hp.two_le ((Nat.centralBinom n).factorization p)).trans (bound.trans cost)
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp pow_le
  have cb : Nat.centralBinom n≤(∏p∈primes (cap J),p)^L := by
    rw [←Nat.prod_pow_factorization_centralBinom,←Finset.prod_pow]
    unfold primes
    rw [capEq,Finset.prod_filter]
    apply Finset.prod_le_prod'
    intro p _
    split_ifs with hp
    · exact Nat.pow_le_pow_right hp.pos (exponents p hp)
    · simp [Nat.factorization_eq_zero_of_non_prime _ hp]
  by_contra! small
  have cb' := cb.trans (Nat.pow_le_pow_left small L)
  have ex : J*L≤n := by dsimp [n,j,L]; nlinarith
  have nle : n≤2^n := (Nat.lt_two_pow_self).le
  have absurd := (Nat.four_pow_lt_mul_centralBinom n nbig).trans_le (Nat.mul_le_mul nle cb')
  rw [←pow_mul,←pow_add] at absurd
  have left : 4^n=2^(n+n) := by rw [pow_add,←mul_pow]; rfl
  rw [left] at absurd
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left ex n))) absurd

theorem prime_avoids {J D:ℕ} (pos:0<D) (bound:D≤2^J) :
    ∃p∈primes (cap J),¬p∣D := by
  by_contra! all
  have inc : primes (cap J)⊆D.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hp).2,all p hp,pos.ne'⟩
  have dvd := (Finset.prod_dvd_prod_of_subset _ _ (fun p:ℕ => p) inc).trans (Nat.prod_primeFactors_dvd D)
  exact (not_lt_of_ge ((Nat.le_of_dvd pos dvd).trans bound)) (primorial_lower J)

def gap (a b:ℕ) := max a b-min a b

theorem gap_dvd {p a b:ℕ} (same:a%p=b%p) : p∣gap a b := by
  rcases le_total a b with hab|hba
  · simpa [gap,max_eq_right hab,min_eq_left hab] using (Nat.modEq_iff_dvd' hab).mp same
  · simpa [gap,max_eq_left hba,min_eq_right hba] using (Nat.modEq_iff_dvd' hba).mp same.symm

/-- The difference product is built only once per unordered pair. -/
theorem difference_product (w:ℕ) (S:Finset ℕ) (bound:∀a∈S,a<2^w) :
    ∃D,0<D ∧ D≤2^(w*S.card.choose 2) ∧ ∀p,¬p∣D→Set.InjOn (fun a:ℕ => a%p) (S:Set ℕ) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp,by simp⟩
  | @insert a S fresh ih =>
    obtain ⟨D,pos,cost,good⟩ := ih (fun b h => bound b (Finset.mem_insert_of_mem h))
    let G := ∏b∈S,gap a b
    have gp : 0<G := Finset.prod_pos fun b hb => by
      have ne : a≠b := fun eq => fresh (eq ▸ hb)
      dsimp [gap]; omega
    have gc : G≤(2^w)^S.card := by
      rw [←Finset.prod_const]
      apply Finset.prod_le_prod'
      intro b hb
      have ha := bound a (Finset.mem_insert_self ..)
      have hb' := bound b (Finset.mem_insert_of_mem hb)
      dsimp [gap]; omega
    refine ⟨D*G,Nat.mul_pos pos gp,?_,?_⟩
    · rw [Finset.card_insert_of_notMem fresh,Nat.choose_succ_succ,Nat.choose_one_right,Nat.mul_add,pow_add]
      rw [←pow_mul] at gc
      simpa [mul_comm,mul_left_comm,mul_assoc] using Nat.mul_le_mul cost gc
    · intro p hpd x hx y hy same
      have d : ¬p∣D := fun dvd => hpd (dvd_mul_of_dvd_left dvd _)
      have g : ¬p∣G := fun dvd => hpd (dvd_mul_of_dvd_right dvd _)
      have avoids (b:ℕ) (hb:b∈S) : a%p≠b%p := fun eq => g ((gap_dvd eq).trans (Finset.dvd_prod_of_mem _ hb))
      rcases Finset.mem_insert.mp hx with hxa|hxs
      · rcases Finset.mem_insert.mp hy with hya|hys
        · exact hxa.trans hya.symm
        · exact (avoids _ hys (hxa ▸ same)).elim
      · rcases Finset.mem_insert.mp hy with hya|hys
        · exact (avoids _ hxs (hya ▸ same.symm)).elim
        · exact good p d hxs hys same

theorem separating_prime (w t:ℕ) (S:Finset ℕ) (size:S.card≤t) (bound:∀a∈S,a<2^w) :
    ∃p∈primes (cap (w*t.choose 2+1)),Set.InjOn (fun a:ℕ => a%p) (S:Set ℕ) := by
  obtain ⟨D,pos,small,good⟩ := difference_product w S bound
  have budget : w*S.card.choose 2≤w*t.choose 2+1 := Nat.le_succ_of_le (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ size))
  obtain ⟨p,hp,ok⟩ := prime_avoids pos (small.trans (Nat.pow_le_pow_right (by decide) budget))
  exact ⟨p,hp,good p ok⟩

end Paper7.NormalBarrier.Isolation

#print axioms Paper7.NormalBarrier.Isolation.primorial_lower
#print axioms Paper7.NormalBarrier.Isolation.separating_prime
