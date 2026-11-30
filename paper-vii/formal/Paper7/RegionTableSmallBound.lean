import Paper7.RegionTableShortInterface

namespace Paper7.RegionHierarchy.Tables
open scoped BigOperators
open WordSimulation.MultiTape

theorem short_words (U d k:ℕ) (large:2≤U) (small:(k:ℝ)≤d*Real.logb 2 U):2^k≤U^d:=by
  have pos:0<(U:ℝ):=by exact_mod_cast (show 0<U by omega)
  have cap:=Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤2 by norm_num) small
  rw [Real.rpow_natCast,mul_comm (d:ℝ),Real.rpow_mul (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) pos,Real.rpow_natCast] at cap
  exact_mod_cast cap

theorem short_cells (U d:ℕ) (a:Fin n→ℕ) (N:n≤U) (large:2≤U) (small:∀v,(a v:ℝ)≤d*Real.logb 2 U):
    (∑v:Fin n,2^a v)≤U^(d+1):=by
  have bound:(∑v:Fin n,2^a v)≤∑_:Fin n,U^d:=Finset.sum_le_sum (fun v _=>short_words U d _ large (small v))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
  rw [pow_succ,Nat.mul_comm]
  exact bound.trans (Nat.mul_le_mul_right _ N)

theorem region_input_count {D:Diagram n} {a:Fin n→ℕ} (U:ℕ) (W:Fin n→ℕ) (P:Code D a S) (v:Fin n) (x:Interface a v) (s:Bank)
    (N:n≤U) (ws:∀u,W u≤U) (width:∀u y,(P.evaluate u y).length=W u) (old:Filled U P s.mem v (FiniteThreshold.number x)):
    s.elapsed+(2^a v-FiniteThreshold.number x)*W v≤(region U W P v x s).elapsed:=by
  generalize eq:2^a v-FiniteThreshold.number x=j
  induction j using Nat.strong_induction_on generalizing s x with
  | h j ih=>
    let m:=record U W P v x s;let next:=advance x
    have rec_:=record_result U W P v x s N ws width old
    have bits:W v≤recordTime U W P v x:=by
      have at_:W v≤wordPrice U a W v:=by change W v≤W v*(2*(1+2*U.size+a v)+1);rw [Nat.mul_add,Nat.mul_one];omega
      unfold recordTime;omega
    have spent:s.elapsed+W v≤m.elapsed:=rec_.2 ▸ Nat.add_le_add_left bits _
    obtain ⟨carry,value⟩:=cursor_digits x
    have cap:=FiniteThreshold.number_lt x
    rw [region]
    by_cases more:next.carry=false
    · rw [dif_pos more];have ne:FiniteThreshold.number x+1≠2^a v:=by change (advance x).carry=false at more;rw [carry,decide_eq_false_iff_not] at more;exact more
      have val_:FiniteThreshold.number next.bits=FiniteThreshold.number x+1:=value.trans (if_neg ne)
      have lt:2^a v-FiniteThreshold.number next.bits<j:=eq ▸ cursor_grows x more
      have rest:=ih _ lt next.bits m (val_.symm ▸ rec_.1) rfl
      have add_:j=(2^a v-FiniteThreshold.number next.bits)+1:=by omega
      change s.elapsed+j*W v≤(region U W P v next.bits m).elapsed
      rw [add_,Nat.succ_mul];omega
    · rw [dif_neg more]
      have yes:next.carry=true:=Bool.eq_true_of_not_eq_false more
      rw [show next.carry=decide (FiniteThreshold.number x+1=2^a v) from carry,decide_eq_true_eq] at yes
      rw [show j=1 by omega,Nat.one_mul];exact spent

end Paper7.RegionHierarchy.Tables
#print axioms Paper7.RegionHierarchy.Tables.short_words
#print axioms Paper7.RegionHierarchy.Tables.region_input_count

