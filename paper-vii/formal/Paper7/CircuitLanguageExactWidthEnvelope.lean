import Paper7.ReductionPolynomialScale

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth
open Asymptotics Filter

def ceiling_ (f : ℕ→ℕ):ℕ→ℕ
  | 0=>f 0
  | n+1=>max (ceiling_ f n) (f (n+1))

theorem under (f : ℕ→ℕ) (i n : ℕ) (small:i≤n):f i≤ceiling_ f n:=by
  induction n with
  | zero=>rw [Nat.le_zero.mp small];rfl
  | succ n ih=>
    rw [ceiling_]
    by_cases h:i≤n
    · exact (ih h).trans (le_max_left ..)
    · rw [show i=n+1 by omega];exact le_max_right ..

theorem attained (f : ℕ→ℕ) (n : ℕ):∃i≤n,ceiling_ f n=f i:=by
  induction n with
  | zero=>exact ⟨0,le_rfl,rfl⟩
  | succ n ih=>
    obtain ⟨i,hi,eq⟩:=ih
    rw [ceiling_]
    rcases le_total (ceiling_ f n) (f (n+1)) with h|h
    · exact ⟨n+1,le_rfl,max_eq_right h⟩
    · exact ⟨i,by omega,(max_eq_left h).trans eq⟩

theorem smooth (f : ℕ→ℕ) (small:(fun i=>(f i:ℝ))=o[atTop](fun i : ℕ=>(i:ℝ))):
    (fun n=>(ceiling_ f n:ℝ))=o[atTop](fun n : ℕ=>(n:ℝ)):=by
  apply IsLittleO.of_bound
  intro ε pos
  obtain ⟨k,cap⟩:=eventually_atTop.mp (small.bound pos)
  let b:=ceiling_ f k
  obtain ⟨m,hm⟩:=exists_nat_ge ((b:ℝ)/ε)
  filter_upwards [eventually_ge_atTop m] with n above
  obtain ⟨i,hi,eq⟩:=attained f n
  simp only [Real.norm_natCast]
  rw [eq]
  by_cases large : k ≤ i
  · have own:=cap i large
    simp only [Real.norm_natCast] at own
    exact own.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) pos.le)
  · have bound:f i≤b:=under f i k (by omega)
    have ratio:(b:ℝ)/ε≤(n:ℝ):=hm.trans (by exact_mod_cast above)
    have big:(b:ℝ)≤(n:ℝ)*ε:=(div_le_iff₀ pos).mp ratio
    rw [mul_comm] at big
    exact (show (f i:ℝ)≤(b:ℝ) by exact_mod_cast bound).trans big

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.smooth

