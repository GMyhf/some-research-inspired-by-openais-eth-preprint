import Paper7.AlgebraPositiveProtocol

/-! Explicit linear expected communication, under the same uniform
positive Hamiltonian-cycle distribution for all balanced cuts of the
loopless graph. The protocol need only be correct on mixed inputs
obtained by combining the two genuine cut projections. -/

namespace Paper7.PositiveProtocol
open PositiveRectangles TourSampling FourierProtocol Finset MainAverage
open scoped Classical BigOperators
variable {n:ℕ}
variable (C:Arc n→Bool) (T:Protocol n)
  (correct:∀p q,T.eval (localData C true p) (localData C false q)=true↔Accept (localData C true p) (localData C false q))

theorem probability (s:Finset (Cycle n)) :
    mean (fun c:Cycle n=>indicator (c∈s))=s.card/n.factorial := by
  rw [mean,number_cycles]
  unfold indicator;rw [←sum_filter];simp

include correct in
theorem short_mass (l d:ℕ) :
    mean (fun c:Cycle n=>indicator (c∈centralFast C T l d))≤(n+2:ℕ)*(n+1:ℕ)*2^l/(2^d:ℕ) := by
  rw [probability]
  have p:(0:ℚ)<n.factorial:=by exact_mod_cast Nat.factorial_pos n
  have z:= short_central C T l d correct
  rw [Nat.factorial_succ] at z
  have zz:(2:ℚ)^d*(centralFast C T l d).card≤(n+2:ℕ)*2^l*((n+1:ℕ)*n.factorial):=by exact_mod_cast z
  apply (div_le_div_iff₀ p (by positivity)).mpr
  push_cast at zz ⊢
  nlinarith only [zz]

include correct in
theorem short_total (large:8≤n+1) (lo:(1:ℚ)/3≤mean (colorWeight C)) (hi:mean (colorWeight C)≤2/3) (l:ℕ) :
    mean (fun c:Cycle n=>indicator (time C T c≤l))≤
      684/(n+1:ℕ)+(n+2:ℕ)*(n+1:ℕ)*2^l/(2^((n+1)/6):ℕ) := by
  let d:=(n+1)/6
  have each (p:Cycle n):indicator (time C T p≤l)≤extreme C p+indicator (p∈centralFast C T l d) := by
    have bo:0≤extreme C p:=by unfold extreme indicator;split <;> norm_num
    have mo:0≤ indicator (p∈centralFast C T l d):=by unfold indicator;split <;> norm_num
    by_cases f:time C T p≤l
    · rw [indicator,if_pos f]
      by_cases b:band C p d
      · have mem:p∈centralFast C T l d:=mem_filter.mpr ⟨mem_univ _,f,b⟩
        rw [indicator,if_pos mem];linarith only [bo]
      · have d0:6*d≤n+1:=Nat.mul_div_le _ _
        have tot:(tails C p).card≤n+1:=card_le_univ _ |>.trans_eq (Fintype.card_fin _)
        have red:=red_size C p
        have bad:cycleRed C p<(n+1:ℕ)/6 ∨5*(n+1:ℕ)/6<cycleRed C p := by
          rcases not_and_or.mp b with x|x
          · left;have num:6*(tails C p).card<n+1:=by change ¬d≤_ at x;omega
            have qq:(6:ℚ)*(tails C p).card<(n+1:ℕ):=by exact_mod_cast num
            linarith only [qq,red]
          · right;have num:5*(n+1)<6*(tails C p).card:=by change ¬d≤_ at x;omega
            have qq:(5:ℚ)*(n+1:ℕ)<6*(tails C p).card:=by exact_mod_cast num
            linarith only [qq,red]
        rw [extreme,indicator,if_pos bad];linarith only [mo]
    · rw [indicator,if_neg f];linarith only [bo,mo]
  exact (mean_mono each).trans ((mean_add ..).le.trans (add_le_add (central large C lo hi) (short_mass C T correct l d)))

theorem power_room (t:ℕ) (h:32≤t) : 1000*(t+1)^2≤2^t := by
  induction t,h using Nat.le_induction with
  | base=>norm_num
  | succ t ht ih=>
    have cmp:1000*(t+1+1)^2≤2*(1000*(t+1)^2):=by nlinarith only [Nat.mul_le_mul ht ht]
    exact cmp.trans (by simpa only [pow_succ,mul_comm] using Nat.mul_le_mul_left 2 ih)

theorem geometric (N:ℕ) (large:4096≤N) :
    4*(N+1)*N*2^(N/12)≤2^(N/6) := by
  let l:=N/12
  have e₁:N+1≤12*(l+1):=by dsimp [l];omega
  have e₂:N≤12*(l+1):=by omega
  have b:4*(N+1)*N≤1000*(l+1)^2:=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 e₁) e₂).trans (by nlinarith only [Nat.zero_le ((l+1)^2)])
  have c:=b.trans (power_room l (by dsimp [l];omega))
  have d:l+l≤N/6:=by dsimp [l];omega
  exact (Nat.mul_le_mul_right (2^l) c).trans (by rw [←pow_add];exact Nat.pow_le_pow_right (by decide) d)

include correct in
theorem expectation (large:4096≤n+1) (lo:(1:ℚ)/3≤mean (colorWeight C)) (hi:mean (colorWeight C)≤2/3) :
    (n+1:ℕ)/26≤mean (fun c:Cycle n=>(time C T c:ℚ)) := by
  let l:=(n+1)/12
  let N:ℚ:=((n+1:ℕ):ℚ)
  have lp:(0:ℚ)≤l:=Nat.cast_nonneg _
  have np:0<N:=by dsimp [N];positivity
  have log:=geometric (n+1) large
  have pm:(n+2:ℕ)*(n+1:ℕ)*2^l/(2^((n+1)/6):ℕ)≤(1:ℚ)/4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have z:(4:ℚ)*(n+2:ℕ)*(n+1:ℕ)*2^l≤(2:ℚ)^((n+1)/6):=by exact_mod_cast log
    push_cast at z ⊢;linarith only [z]
  have base:(684:ℚ)/N≤1/4:=by
    apply (div_le_iff₀ np).mpr
    have h:(4096:ℚ)≤N:=by dsimp [N];exact_mod_cast large
    linarith only [h]
  have short:mean (fun c:Cycle n=>indicator (time C T c≤l))≤1/2:=by
    have s:=short_total C T correct (by omega) lo hi l
    change _≤684/N+_ at s;linarith only [s,base,pm]
  have each (c:Cycle n) : (l:ℚ)*(1-indicator (time C T c≤l))≤time C T c := by
    unfold indicator;split
    · simp
    · next h=>simp;exact_mod_cast (Nat.le_of_lt (lt_of_not_ge h))
  have z:=mean_mono each
  have nn:Nonempty (Cycle n):=Fintype.card_pos_iff.mp ((number_cycles n).symm ▸ Nat.factorial_pos n)
  letI : Nonempty (Cycle n):=nn
  have m:mean (fun c:Cycle n=>(l:ℚ)*(1-indicator (time C T c≤l)))=(l:ℚ)*(1-mean (fun c:Cycle n=>indicator (time C T c≤l))) := by
    rw [AnalysisSplit.mean_scale,mean_sub,mean_const]
  rw [m] at z
  have n_l:n+1≤13*l:=by dsimp [l];omega
  have bound:N≤(13:ℚ)*(l:ℚ):=by dsimp [N];exact_mod_cast n_l
  change N/26≤_
  nlinarith only [z,bound,mul_le_mul_of_nonneg_left short lp]

#print axioms short_mass
#print axioms short_total
#print axioms geometric
#print axioms expectation
end Paper7.PositiveProtocol
