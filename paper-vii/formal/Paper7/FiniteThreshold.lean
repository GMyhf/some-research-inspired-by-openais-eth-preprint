import Paper7.BooleanExpressions
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pi

/-! Linear-size unsigned comparisons and their exact witness multiplicity. -/

namespace Paper7.FiniteThreshold

open BooleanExpressions

def number : {n : ℕ} → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n+1, x => (if x 0 then 2^n else 0) + number (fun i => x i.succ)

theorem number_lt {n : ℕ} (x : Fin n → Bool) : number x < 2^n := by
  induction n with
  | zero => simp [number]
  | succ n ih =>
    have ht := ih (fun i => x i.succ)
    cases h : x 0 <;> simp only [number, h, Bool.false_eq_true, if_false, if_true,
      Nat.pow_succ] <;> omega

theorem number_injective (n : ℕ) : Function.Injective (@number n) := by
  induction n with
  | zero => intro a b _; exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    intro a b he
    have ha := number_lt (fun i => a i.succ)
    have hb := number_lt (fun i => b i.succ)
    have head : a 0 = b 0 := by
      cases h₁ : a 0 <;> cases h₂ : b 0
      · rfl
      · simp [number,h₁,h₂] at he
        omega
      · simp [number,h₁,h₂] at he
        omega
      · rfl
    have tail : (fun i : Fin n => a i.succ) = (fun i : Fin n => b i.succ) := by
      apply ih
      simp only [number,head] at he
      omega
    funext i
    exact Fin.cases head (fun j => congrFun tail j) i

theorem number_surjective (n : ℕ) (m : ℕ) (hm : m < 2^n) :
    ∃ x : Fin n → Bool, number x = m := by
  induction n generalizing m with
  | zero => exact ⟨Fin.elim0, by simp [number] at *; omega⟩
  | succ n ih =>
    by_cases h : m < 2^n
    · obtain ⟨tail,ht⟩ := ih m h
      exact ⟨Fin.cases false tail,by simp [number,ht]⟩
    · have hsub : m-2^n < 2^n := by
        simp only [Nat.pow_succ] at hm
        omega
      obtain ⟨tail,ht⟩ := ih (m-2^n) hsub
      refine ⟨Fin.cases true tail,?_⟩
      simp only [number,Fin.cases_zero,Fin.cases_succ,if_true,ht]
      omega

/-- Computable most-significant-first digits on a word of known width. -/
def digits : (n : ℕ) → ℕ → (Fin n → Bool)
  | 0, _ => Fin.elim0
  | n+1, m => Fin.cases (decide (2^n ≤ m)) (digits n (m % 2^n))

theorem number_digits (n m : ℕ) (hm : m < 2^n) : number (digits n m) = m := by
  induction n generalizing m with
  | zero => simp [number] at *; omega
  | succ n ih =>
    have hp : 0 < 2^n := Nat.two_pow_pos n
    have hd := ih (m % 2^n) (Nat.mod_lt _ hp)
    simp only [digits,number,Fin.cases_zero,Fin.cases_succ,decide_eq_true_eq,hd]
    by_cases h : 2^n ≤ m
    · rw [if_pos h, Nat.mod_eq_sub_mod h]
      have ht : m-2^n < 2^n := by simp only [Nat.pow_succ] at hm; omega
      rw [Nat.mod_eq_of_lt ht]
      omega
    · rw [if_neg h,Nat.mod_eq_of_lt (by omega),zero_add]

noncomputable def wordEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2^n) :=
  Equiv.ofBijective (fun x => ⟨number x,number_lt x⟩) ⟨
    fun a b h => number_injective n (congrArg Fin.val h),by
      intro v
      obtain ⟨x,hx⟩ := number_surjective n v.val v.isLt
      exact ⟨x,Fin.ext hx⟩⟩

noncomputable def thresholdEquiv (n u : ℕ) (hu : u ≤ 2^n) :
    {x : Fin n → Bool // number x < u} ≃ Fin u where
  toFun x := ⟨number x.val,x.property⟩
  invFun k := ⟨(wordEquiv n).symm ⟨k.val,k.isLt.trans_le hu⟩,by
    have he := congrArg Fin.val ((wordEquiv n).apply_symm_apply
      ⟨k.val,k.isLt.trans_le hu⟩)
    change number ((wordEquiv n).symm ⟨k.val,k.isLt.trans_le hu⟩) = k.val at he
    rw [he]
    exact k.isLt⟩
  left_inv x := by
    apply Subtype.ext
    exact (wordEquiv n).symm_apply_apply x.val
  right_inv k := by
    apply Fin.ext
    exact congrArg (fun z : Fin (2^n) => z.val) ((wordEquiv n).apply_symm_apply
      ⟨k.val,k.isLt.trans_le hu⟩)

theorem threshold_count (n u : ℕ) (hu : u ≤ 2^n) :
    Nat.card {x : Fin n → Bool // number x < u} = u := by
  rw [Nat.card_congr (thresholdEquiv n u hu),Nat.card_fin]

variable {I : Type*}

/-- The threshold digits occur only as constant instructions. Their actual
values will become unit-clause polarities in the definitional CNF. -/
def lessConstant : {n : ℕ} → (Fin n → I) → (Fin n → Bool) → Expr I
  | 0, _, _ => .constant false
  | _+1, a, b =>
      .or (.and (.not (.input (a 0))) (.constant (b 0)))
        (.and
          (.or (.and (.input (a 0)) (.constant (b 0)))
            (.and (.not (.input (a 0))) (.not (.constant (b 0)))))
          (lessConstant (fun i => a i.succ) (fun i => b i.succ)))

theorem lessConstant_charge {n : ℕ} (a : Fin n → I) (b : Fin n → Bool) :
    (lessConstant a b).charge = 23*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [lessConstant,Expr.charge,ih]; omega

theorem lessConstant_correct {n : ℕ} (a : Fin n → I) (b : Fin n → Bool) (x : I → Bool) :
    (lessConstant a b).eval x = true ↔ number (x ∘ a) < number b := by
  induction n with
  | zero => simp [lessConstant,Expr.eval,number]
  | succ n ih =>
    have ht := ih (fun i => a i.succ) (fun i => b i.succ)
    simp only [Function.comp_def] at ht
    have ha := number_lt (fun i => x (a i.succ))
    have hb := number_lt (fun i => b i.succ)
    cases hx : x (a 0) <;> cases hy : b 0 <;>
      simp [lessConstant,Expr.eval,hx,hy,number] <;> omega

#print axioms number_lt
#print axioms number_injective
#print axioms number_surjective
#print axioms number_digits
#print axioms wordEquiv
#print axioms thresholdEquiv
#print axioms threshold_count
#print axioms lessConstant_charge
#print axioms lessConstant_correct

end Paper7.FiniteThreshold
