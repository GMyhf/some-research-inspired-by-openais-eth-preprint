import Paper7.FinitePrecisionBitPrice
import Paper7.AlgebraMaskProfile

/-! The two-site prices are realized over the given field. The actual identity
wire of matrix rank provides both local restrictions. This proves the finite
extremal result without an existence premise for a price system. -/

noncomputable section
namespace Paper7.TwoSitePrice
open scoped Matrix
open MaskRank
variable {K I J:Type} [Field K] [Fintype I] [Fintype J]

def price (L:ℝ) (M:Matrix I J K):WithBot ℝ:=
  if M.rank=0 then ⊥ else ((L*Real.logb 2 M.rank:ℝ):WithBot ℝ)

def finite (K:Type) [Field K] (L:ℝ) (hL:0≤L):Laws K L where
  value:=price L
  restrict M a b:=by
    let N:=a*M*b
    have reduced:N.rank≤M.rank:=(Matrix.rank_mul_le_left (a*M) b).trans (Matrix.rank_mul_le_right a M)
    change price L N≤price L M
    unfold price
    by_cases zero:N.rank=0
    · rw [if_pos zero];exact bot_le
    · have pos:=Nat.pos_of_ne_zero zero
      have nM:=Nat.ne_of_gt (lt_of_lt_of_le pos reduced)
      rw [if_neg zero,if_neg nM,WithBot.coe_le_coe]
      exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast pos)
        (by exact_mod_cast reduced)) hL
  copy n hn:=by simp [price,Matrix.rank_one,Nat.ne_of_gt hn]
  zero:=by simp [price]

theorem unique (L:ℝ) (S:Laws K L) (M:Matrix I J K):S.value M=price L M:=by
  by_cases hz:M.rank=0
  · rw [price,if_pos hz,(zero_iff _).mp hz,S.zero]
  · rw [price,if_neg hz,normalized S M (Nat.pos_of_ne_zero hz)]

variable {r P j:ℕ} (s:Fin r→ℕ) (hj:j<P)
variable {X Y:Type} [Fintype X] [Fintype Y]
variable (A:Matrix X (Fin r) (ZMod (2^P))) (B:Matrix (Fin r) Y (ZMod (2^P)))
variable (L:ℝ) (dist:0<L)
include hj dist in
theorem maximum (nz:observed (j:=j) s A B≠0):
    price L (observed (j:=j) s A B)≤((L*Real.logb 2 (gamma (P:=P) (j:=j) s):ℝ):WithBot ℝ):=
  extremal s hj A B (finite F₂ L dist.le) dist.le nz

include hj dist in
theorem realized (pos:0<gamma (P:=P) (j:=j) s):
    price L (witness (P:=P) (j:=j) s)=((L*Real.logb 2 (gamma (P:=P) (j:=j) s):ℝ):WithBot ℝ) ∧
    (∀t:ℕ,∀_ht:0<t,∀hp:t≤P,IsLeast {k|Filtered.Factors
      ((GeometricBudget.universal (fun i=>(2:ZMod (2^P))^s i)).map
        (ZMod.castHom (pow_dvd_pow 2 hp) (ZMod (2^t)))) k} (Nat.card {i//s i<t})) :=
  ⟨attained s hj (finite F₂ L dist.le) pos,fun t ht hp=>universal_profile s t ht hp⟩

include hj dist in
theorem all_zero (hz:gamma (P:=P) (j:=j) s=0):observed (j:=j) s A B=0 ∧
    price L (observed (j:=j) s A B)=⊥:=
  vanishes s hj A B (finite F₂ L dist.le) hz
end Paper7.TwoSitePrice
#print axioms Paper7.TwoSitePrice.finite
#print axioms Paper7.TwoSitePrice.realized
