import Paper7.TruthPins

/-! Dynamic weight bits are true verifier inputs. Each zero weight has
one forced-zero witness; a positive weight w has exactly w witnesses. -/

namespace Paper7.DynamicThreshold

open BooleanExpressions FiniteThreshold

variable {I : Type*}

def less : {n : ℕ} → (Fin n → I) → (Fin n → I) → Expr I
  | 0, _, _ => .constant false
  | _+1, a, b =>
      .or (.and (.not (.input (a 0))) (.input (b 0)))
        (.and
          (.or (.and (.input (a 0)) (.input (b 0)))
            (.and (.not (.input (a 0))) (.not (.input (b 0)))))
          (less (fun i => a i.succ) (fun i => b i.succ)))

theorem less_charge {n : ℕ} (a b : Fin n → I) : (less a b).charge=23*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [less,Expr.charge,ih]; omega

theorem less_correct {n : ℕ} (a b : Fin n → I) (x : I → Bool) :
    (less a b).eval x=true ↔ number (x ∘ a)<number (x ∘ b) := by
  induction n with
  | zero => simp [less,Expr.eval,number]
  | succ n ih =>
    have ht := ih (fun i => a i.succ) (fun i => b i.succ)
    simp only [Function.comp_def] at ht
    have ha := number_lt (fun i => x (a i.succ))
    have hb := number_lt (fun i => x (b i.succ))
    cases hx : x (a 0) <;> cases hy : x (b 0) <;>
      simp [less,Expr.eval,hx,hy,number] <;> omega

def zero {n : ℕ} (a : Fin n → I) : Expr I :=
  all (List.ofFn (fun i => .not (.input (a i))))

theorem zero_charge {n : ℕ} (a : Fin n → I) : (zero a).charge=4*n+1 := by
  simp [zero,all_charge,List.sum_ofFn,Expr.charge]
  omega

theorem zero_correct {n : ℕ} (a : Fin n → I) (x : I → Bool) :
    (zero a).eval x=true ↔ number (x ∘ a)=0 := by
  simp [zero,all_eval,Expr.eval,HamiltonianVerifier.number_zero,Function.comp_def]

def guard {n : ℕ} (a y : Fin n → I) : Expr I :=
  .or (.and (zero a) (zero y)) (.and (.not (zero a)) (less y a))

theorem guard_charge {n : ℕ} (a y : Fin n → I) : (guard a y).charge=35*n+12 := by
  simp only [guard,Expr.charge,zero_charge,less_charge]
  omega

theorem guard_correct {n : ℕ} (a y : Fin n → I) (x : I → Bool) :
    (guard a y).eval x=true ↔ number (x ∘ y)<max 1 (number (x ∘ a)) := by
  have ha := zero_correct a x
  have hy := zero_correct y x
  have hl := less_correct y a x
  cases hz : (zero a).eval x
  · have hn : number (x ∘ a)≠0 := by
      intro h
      have hh := ha.mpr h
      rw [hz] at hh
      contradiction
    simpa [guard,Expr.eval,hz,max_eq_right (by omega : 1≤number (x ∘ a))] using hl
  · have hn := ha.mp hz
    simpa [guard,Expr.eval,hz,hn] using hy

theorem witness_count {n : ℕ} (a : Fin n → Bool) :
    Nat.card {y : Fin n → Bool // number y<max 1 (number a)}=max 1 (number a) := by
  apply threshold_count
  exact max_le (Nat.one_le_two_pow) (number_lt a).le

variable {E : Type} [Fintype E]

noncomputable def witnessEquiv (n : ℕ) (a : E → Fin n → Bool) :
    {y : E → Fin n → Bool // ∀ e, number (y e)<max 1 (number (a e))} ≃
      ((e : E) → Fin (max 1 (number (a e)))) where
  toFun y e := ⟨number (y.val e),y.property e⟩
  invFun v := ⟨fun e => (thresholdEquiv n (max 1 (number (a e)))
      (max_le Nat.one_le_two_pow (number_lt (a e)).le)).symm (v e) |>.val,
    fun e => ((thresholdEquiv n (max 1 (number (a e)))
      (max_le Nat.one_le_two_pow (number_lt (a e)).le)).symm (v e)).property⟩
  left_inv y := by
    apply Subtype.ext
    funext e
    exact congrArg Subtype.val ((thresholdEquiv n (max 1 (number (a e)))
      (max_le Nat.one_le_two_pow (number_lt (a e)).le)).symm_apply_apply ⟨y.val e,y.property e⟩)
  right_inv v := by
    funext e
    exact (thresholdEquiv n (max 1 (number (a e)))
      (max_le Nat.one_le_two_pow (number_lt (a e)).le)).apply_symm_apply (v e)

theorem joint_count (n : ℕ) (a : E → Fin n → Bool) :
    Nat.card {y : E → Fin n → Bool // ∀ e, number (y e)<max 1 (number (a e))}=
      ∏ e, max 1 (number (a e)) := by
  classical
  rw [Nat.card_congr (witnessEquiv n a),Nat.card_eq_fintype_card,Fintype.card_pi]
  simp

#print axioms less_correct
#print axioms guard_correct
#print axioms guard_charge
#print axioms witnessEquiv
#print axioms joint_count

end Paper7.DynamicThreshold
