import Paper7.FinitePrecisionPromiseConductor
import Mathlib.Data.Fintype.Card

/-! Explicit bit length bound on the conductor and the resulting
unconditional realization of every target on a supplied finite sample. -/

namespace Paper7.PromisePrecision

open FinitePrecision
open TruncatedProbeMenu (Base)
open scoped BigOperators

variable {I S : Type*} [Fintype S] [DecidableEq S]

theorem conductor_bit_bound (raw:I→S→ℤ) (hd:DistinctRows raw) (B:ℕ)
    (size:∀i x,(raw i x).natAbs≤2^B) :
    conductorBound raw hd≤(Fintype.card S-1)*(B+1) := by
  apply Finset.sup_le
  intro x _
  have hdif (y:{y:S // y≠x}) : gapOrder raw hd x y (Ne.symm y.property)≤B+1 := by
    obtain ⟨i,hi⟩:=hd x y (Ne.symm y.property)
    let n:=(raw i x-raw i y).natAbs
    have hn : n≠0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hi)
    have hpow : 2^(n.factorization 2)≤n :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr le_rfl)
    have htri : n≤(raw i x).natAbs+(raw i y).natAbs := by
      simpa only [n,sub_eq_add_neg,Int.natAbs_neg] using Int.natAbs_add_le (raw i x) (-(raw i y))
    have hupper : n≤2^(B+1) := by
      have h1:=size i x
      have h2:=size i y
      rw [pow_succ];omega
    exact (gapOrder_min raw hd x y (Ne.symm y.property) i hi).trans
      ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (hpow.trans hupper))
  have hsum:=Finset.sum_le_sum (fun (y:{y:S // y≠x}) (_:y∈Finset.univ)=>hdif y)
  simpa only [pointDepth,Finset.sum_const,Finset.card_univ,Fintype.card_subtype_compl,
    Fintype.card_subtype_eq,smul_eq_mul] using hsum

theorem sample_precision_bound (raw:I→S→ℤ) (hd:DistinctRows raw) (B w:ℕ)
    (size:∀i x,(raw i x).natAbs≤2^B) (f:S→Word w) :
    ∃a≤(Fintype.card S-1)*(B+1),Terminal raw [] w a f :=
  ⟨_,conductor_bit_bound raw hd B size,all_sampled_tables raw hd w f⟩

#print axioms conductor_bit_bound
#print axioms sample_precision_bound

end Paper7.PromisePrecision
