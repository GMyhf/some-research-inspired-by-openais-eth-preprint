import Paper7.GlobalParityMonicDensity
import Mathlib.Analysis.Complex.Exponential

/-! The actual finite uniform product of 8m candidate coefficient words,
including every all-failure string. -/
noncomputable section
namespace Paper7.GlobalParityExactDegree
open Finset
open scoped Classical
def misses (m r:ℕ):= {u:Fin r→Bits m // ∀j,u j∉successful m}
def missedEquiv (m r:ℕ):misses m r≃(Fin r→((successful m)ᶜ:Finset (Bits m))):=
  ⟨fun u j=>⟨u.1 j,Finset.mem_compl.mpr (u.2 j)⟩,
    fun v=>⟨fun j=>(v j).1,fun j=>Finset.mem_compl.mp (v j).2⟩,
    fun _=>rfl,fun _=>rfl⟩
noncomputable instance (m r:ℕ):Fintype (misses m r):=Fintype.ofEquiv _ (missedEquiv m r).symm
theorem all_count (m r:ℕ):Fintype.card (Fin r→Bits m)=(2^m)^r:=by simp [Bits]
theorem miss_count (m r:ℕ):Fintype.card (misses m r)=(2^m-(successful m).card)^r:=by
  rw [Fintype.card_congr (missedEquiv m r)]
  simp [Bits]
theorem all_miss_bound (m:ℕ) (hm:2≤m):
    (Fintype.card (misses m (8*m)):ℝ)/Fintype.card (Fin (8*m)→Bits m)≤Real.exp (-4):=by
  rw [miss_count,all_count]
  have sub_:(successful m).card≤2^m:=by simpa [Bits] using (successful m).card_le_univ
  rw [Nat.cast_pow,Nat.cast_sub sub_,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow]
  push_cast
  have qm:(0:ℝ)<2^m:=by positivity
  have pos:(0:ℝ)<m:=by exact_mod_cast (show 0<m by omega)
  have den:(2:ℝ)^m≤2*m*(successful m).card:=by exact_mod_cast density m hm
  have one_:((2:ℝ)^m-(successful m).card)/2^m≤1-1/(2*m):=by
    apply (div_le_iff₀ qm).mpr
    have lower:(2:ℝ)^m/(2*m)≤(successful m).card:=(div_le_iff₀ (by positivity)).mpr (by nlinarith)
    calc (2:ℝ)^m-(successful m).card≤2^m-2^m/(2*m):=by linarith
         _=(1-1/(2*m))*2^m:=by ring
  rw [←div_pow]
  have bound:=pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr (by exact_mod_cast sub_)) qm.le)
    (one_.trans (show 1-1/(2*(m:ℝ))≤Real.exp (-(1/(2*(m:ℝ)))) by
      linarith [Real.add_one_le_exp (-(1/(2*(m:ℝ))))])) (8*m)
  apply bound.trans_eq
  rw [←Real.exp_nat_mul]
  congr 1
  push_cast
  field_simp
  ring
theorem exp_four:Real.exp (-4)<1/16:=by
  have h:(2:ℝ)<Real.exp 1:=by linarith [Real.add_one_lt_exp (by norm_num : (1:ℝ)≠0)]
  have p:=pow_lt_pow_left₀ h (by norm_num : (0:ℝ)≤2) (by decide : (4:ℕ)≠0)
  rw [←Real.exp_nat_mul] at p
  norm_num at p
  rw [Real.exp_neg]
  simpa only [one_div] using (one_div_lt_one_div_of_lt (by norm_num) p)
#print axioms all_miss_bound
#print axioms exp_four
end Paper7.GlobalParityExactDegree
end
