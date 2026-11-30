import Paper7.NormalBarrierQuotientWalshIntegerFile

/-! A second Boolean transform tests all periods simultaneously.  The
zero-frequency difference is nonnegative and strictly smaller than the
word modulus, even for the constant indicator and the zero-dimensional cube. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.PeriodTest
open QuadraticVerifier TraceSlices BinaryBasis FinitePrecision FastWalsh
open scoped Classical BigOperators

def support (h : X k → Bool) (v : X k) := decide (coefficient (indicator h) v ≠ 0)
def difference (s : X k → Bool) (u : X k) := coefficient (indicator s) 0 - coefficient (indicator s) u
def disagreement (s : X k → Bool) (u x : X k) : ℤ := if s x = true ∧ dot u x≠0 then 2 else 0

theorem sum_difference (s : X k → Bool) (u : X k) : difference s u = ∑x,disagreement s u x := by
  unfold difference coefficient
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have zero : dot (0:X k) x=0 := by simp [dot]
  rw [zero,phase_zero,mul_one]
  by_cases orth : dot u x=0 <;> cases on_ : s x <;> simp [indicator,disagreement,phase,orth,on_]

theorem nonnegative (s : X k → Bool) (u x : X k) : 0≤disagreement s u x := by
  unfold disagreement;split <;> decide

theorem bounds (s : X k → Bool) (u : X k) : 0≤difference s u ∧ difference s u<(2:ℤ)^(k+1) := by
  rw [sum_difference]
  refine ⟨Finset.sum_nonneg (fun x _ => nonnegative s u x),?_⟩
  have z : dot u (0:X k)=0 := by simp [dot]
  have strict : (∑x,disagreement s u x)<∑_x : X k,(2:ℤ) := by
    apply Finset.sum_lt_sum
    · intro x _
      unfold disagreement;split <;> decide
    · exact ⟨0,Finset.mem_univ _,by simp [disagreement,z]⟩
  simpa [pow_succ] using strict

theorem equal_words (s : X k → Bool) (u : X k) :
    (coefficient (indicator s) u:Word (k+1))=(coefficient (indicator s) 0:Word (k+1)) ↔
      ∀x, s x=true → dot u x=0 := by
  have ct := bounds s u
  have integral : (difference s u:Word (k+1))=0 ↔ difference s u=0 := by
    constructor
    · intro hz
      have divides := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2^(k+1))).mp hz
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs divides
      have less : ((difference s u).natAbs:ℤ)<(2:ℤ)^(k+1) := by rw [Int.natCast_natAbs,abs_of_nonneg ct.1];exact ct.2
      exact_mod_cast less
    · intro hz;rw [hz];simp
  rw [←sub_eq_zero,←neg_eq_zero]
  have combine : -((coefficient (indicator s) u:Word (k+1))-(coefficient (indicator s) 0:Word (k+1))) =
      (difference s u:Word (k+1)) := by rw [neg_sub,difference,Int.cast_sub]
  rw [combine,integral,sum_difference,Finset.sum_eq_zero_iff_of_nonneg (fun x _ => nonnegative s u x)]
  simp only [Finset.mem_univ,true_implies]
  constructor
  · intro all_ x on_
    by_contra nz
    have h := all_ x
    simp [disagreement,on_,nz] at h
  · intro annih x
    by_cases on_ : s x=true
    · simp [disagreement,on_,annih x on_]
    · simp [disagreement,on_]

theorem spectrum_value (h : X k → Bool) (v : X k) : coefficient (indicator h) v=walshCoeff h (form (packed v)) := by
  unfold coefficient walshCoeff
  apply Finset.sum_congr rfl
  intro x _
  change indicator h x*phase (dot v x)=(if h x then 1 else 0)*phase (dot (BinaryBasis.entry (packed v)) x)
  rw [show BinaryBasis.entry (packed v)=v from funext (entry_packed v)]
  rfl

theorem period (h : X k → Bool) (u : X k) :
    (coefficient (indicator (support h)) u:Word (k+1))=(coefficient (indicator (support h)) 0:Word (k+1)) ↔
      u∈periods h := by
  rw [equal_words,period_coords]
  have orth (v : X k) : dot u v = form (packed v) u := by
    change dot u v=dot (BinaryBasis.entry (packed v)) u
    rw [show BinaryBasis.entry (packed v)=v from funext (entry_packed v)]
    unfold dot;exact Finset.sum_congr rfl (fun j _ => mul_comm ..)
  constructor
  · intro annih f hf
    have live : support h (coeff f)=true := by
      rw [support,decide_eq_true_eq,spectrum_value,all_forms]
      exact (Finset.mem_filter.mp hf).2
    have at_ := annih (coeff f) live
    rwa [orth,all_forms] at at_
  · intro kill v live
    rw [orth]
    apply kill _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩)
    rw [support,decide_eq_true_eq,spectrum_value] at live
    exact live

theorem multiplicity (h : X k → Bool) : Fintype.card (periods h)=2^(k-dimension h) := by
  rw [Module.card_eq_pow_finrank (K:=F),ZMod.card]
  congr 1
  have eq_ := (periods h).finrank_quotient_add_finrank (R:=F)
  rw [show Module.finrank F (X k)=k from Module.finrank_fin_fun F] at eq_
  unfold dimension;omega

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.PeriodTest

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.PeriodTest.period
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.PeriodTest.multiplicity
