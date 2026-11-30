import Paper7.AlgebraCanonicalLift
import Paper7.BooleanExpressions

/-! Binary numeral and linear-size comparison, equality, and quantifier
formulas for the ordinary pinned model-count construction. -/

namespace Paper7.CountCNF

open CanonicalLift BooleanExpressions
open scoped BigOperators

noncomputable def numeral (w : ℕ) : Fin (2^w) ≃ (Fin w→Bool) :=
  Equiv.ofBijective (bits w) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro x y he
    apply Fin.ext
    rw [←bits_value w x,←bits_value w y,he],by simp⟩)

theorem unsigned_value {w : ℕ} (x : Fin w→Bool) :
    (numeral w |>.symm x).val=∑k : Fin w, (if x k then 2^k.val else 0 : ℕ) := by
  have h := bits_value w ((numeral w).symm x)
  have hh : bits w ((numeral w).symm x)=x := (numeral w).apply_symm_apply _
  rwa [hh,eq_comm] at h

variable {I : Type*}

def every : (n : ℕ)→(Fin n→Expr I)→Expr I
  | 0, _ => .constant true
  | n+1, f => .and (f 0) (every n (fun i => f i.succ))

def someBit : (n : ℕ)→(Fin n→Expr I)→Expr I
  | 0, _ => .constant false
  | n+1, f => .or (f 0) (someBit n (fun i => f i.succ))

theorem every_eval (n : ℕ) (f : Fin n→Expr I) (x : I→Bool) :
    (every n f).eval x=true ↔ ∀i,(f i).eval x=true := by
  induction n with
  | zero => simp [every,Expr.eval]
  | succ n ih => simp [every,Expr.eval,ih,Fin.forall_fin_succ]

theorem some_eval (n : ℕ) (f : Fin n→Expr I) (x : I→Bool) :
    (someBit n f).eval x=true ↔ ∃i,(f i).eval x=true := by
  induction n with
  | zero => simp [someBit,Expr.eval]
  | succ n ih => simp [someBit,Expr.eval,ih,Fin.exists_fin_succ]

theorem every_cost (n C : ℕ) (f : Fin n→Expr I) (hc : ∀i,(f i).charge≤C) :
    (every n f).charge≤1+n*(C+2) := by
  induction n with
  | zero => simp [every,Expr.charge]
  | succ n ih =>
    have ht := ih (fun i => f i.succ) (fun i => hc i.succ)
    simp only [every,Expr.charge,Nat.succ_mul]; have := hc 0; omega

theorem some_cost (n C : ℕ) (f : Fin n→Expr I) (hc : ∀i,(f i).charge≤C) :
    (someBit n f).charge≤1+n*(C+3) := by
  induction n with
  | zero => simp [someBit,Expr.charge]
  | succ n ih =>
    have ht := ih (fun i => f i.succ) (fun i => hc i.succ)
    simp only [someBit,Expr.charge,Nat.succ_mul]; have := hc 0; omega

def equalBit (a b : Expr I) : Expr I := .or (.and a b) (.and (.not a) (.not b))

theorem equalBit_eval (x : I→Bool) (a b : Expr I) :
    (equalBit a b).eval x=true ↔ a.eval x=b.eval x := by
  cases h₁ : a.eval x <;> cases h₂ : b.eval x <;> simp [equalBit,Expr.eval,h₁,h₂]

def cmp : (w : ℕ)→(Fin w→I)→(Fin w→I)→Expr I
  | 0, _, _ => .constant false
  | w+1, a, b =>
    let x := Expr.input (a (Fin.last w))
    let y := Expr.input (b (Fin.last w))
    .or (.and (.not x) y) (.and (equalBit x y) (cmp w (fun i => a i.castSucc) (fun i => b i.castSucc)))

theorem cmp_eval {w : ℕ} (a b : Fin w→I) (x : I→Bool) : (cmp w a b).eval x=true ↔
    (numeral w).symm (x ∘ a)<(numeral w).symm (x ∘ b) := by
  induction w with
  | zero => simp [cmp,Expr.eval,Fin.lt_iff_val_lt_val]
  | succ w ih =>
    let A := (numeral w).symm (fun i => x (a i.castSucc))
    let B := (numeral w).symm (fun i => x (b i.castSucc))
    have hx (c : Fin (w+1)→I) : ((numeral (w+1)).symm (x ∘ c)).val =
        ((numeral w).symm (fun i => x (c i.castSucc))).val + (if x (c (Fin.last w)) then 2^w else 0) := by
      rw [unsigned_value,Fin.sum_univ_castSucc,unsigned_value]; rfl
    have htail : (cmp w (fun i => a i.castSucc) (fun i => b i.castSucc)).eval x=true ↔ A.val<B.val := ih _ _
    have hA := A.isLt
    have hB := B.isLt
    rw [Fin.lt_iff_val_lt_val,hx,hx]
    change _ ↔ A.val+_ < B.val+_
    simp only [cmp,Expr.eval,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',equalBit_eval,htail]
    cases ha : x (a (Fin.last w)) <;> cases hb : x (b (Fin.last w)) <;>
      simp <;> omega

theorem cmp_cost (w : ℕ) (a b : Fin w→I) : (cmp w a b).charge≤1+25*w := by
  induction w with
  | zero => simp [cmp,Expr.charge]
  | succ w ih =>
    have hh := ih (fun i => a i.castSucc) (fun i => b i.castSucc)
    simp only [cmp,equalBit,Expr.charge]; omega

def codeTest {w : ℕ} (coord : Fin w→I) (value : Fin w→Bool) : Expr I :=
  every w (fun i => if value i then .input (coord i) else .not (.input (coord i)))

theorem code_eval {w : ℕ} (coord : Fin w→I) (value : Fin w→Bool) (x : I→Bool) :
    (codeTest coord value).eval x=true ↔ (x ∘ coord)=value := by
  rw [codeTest,every_eval]
  constructor
  · intro h; funext i; have hi := h i
    cases hv : value i <;> simpa [hv,Expr.eval] using hi
  · intro h i; have hi := congrFun h i; change x (coord i)=value i at hi
    cases hv : value i <;> simp [hv,hi,Expr.eval]

theorem code_cost {w : ℕ} (coord : Fin w→I) (value : Fin w→Bool) :
    (codeTest coord value).charge≤1+4*w := by
  have h := every_cost w 2 (fun i => if value i then Expr.input (coord i) else Expr.not (.input (coord i))) (by
    intro i; by_cases hi : value i <;> simp [hi,Expr.charge])
  simpa [codeTest,Nat.mul_comm] using h

#print axioms unsigned_value
#print axioms cmp_eval
#print axioms cmp_cost
#print axioms code_eval

end Paper7.CountCNF
