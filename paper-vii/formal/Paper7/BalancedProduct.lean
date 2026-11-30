import Paper7.PortTableCircuit
import Paper7.FiniteThreshold
import Mathlib.Data.Nat.Log

namespace Paper7.BalancedProduct

open TreeDescent FiniteArithmetic HomogeneousCompilation
open scoped BigOperators Classical

variable {R S I J : Type} [CommRing R] [CommRing S]

def depth : Expr R I → ℕ
  | .atom _ => 0
  | .binary _ a b => max (depth a) (depth b)+1

omit [CommRing R] in
theorem depth_le_ops (e : Expr R I) : depth e≤e.ops := by
  induction e with
  | atom _ => rfl
  | binary _ _ _ ha hb => simp only [depth,Expr.ops]; omega

def tree : (h : ℕ) → ((Fin h → Bool) → Expr R I) → Expr R I
  | 0,f => f Fin.elim0
  | h+1,f => .binary .mul
      (tree h (fun x => f (Fin.cons false x)))
      (tree h (fun x => f (Fin.cons true x)))

theorem tree_value (h : ℕ) (f : (Fin h → Bool) → Expr R I)
    (q : R →+* S) (x : I → S) :
    (tree h f).evalMap q x=∏ b,(f b).evalMap q x := by
  induction h with
  | zero =>
    have he : ∀ b : Fin 0 → Bool,b=Fin.elim0 := fun b => by funext i; exact i.elim0
    simp [tree,he]
  | succ h ih =>
    simp only [tree,Expr.evalMap,Op.eval,ih]
    rw [← (Fin.consEquiv (fun _ : Fin (h+1) => Bool)).prod_comp
      (fun b => (f b).evalMap q x),Fintype.prod_prod_type]
    simp only [Fin.consEquiv,Fintype.prod_bool]
    exact mul_comm _ _

omit [CommRing R] in
theorem tree_cost (h : ℕ) (f : (Fin h → Bool) → Expr R I) (B : ℕ)
    (hf : ∀ b,(f b).ops≤B) : (tree h f).ops+1≤2^h*(B+1) := by
  induction h with
  | zero => simpa [tree] using Nat.add_le_add_right (hf Fin.elim0) 1
  | succ h ih =>
    have hl := ih (fun x => f (Fin.cons false x)) (fun x => hf _)
    have hr := ih (fun x => f (Fin.cons true x)) (fun x => hf _)
    simp only [tree,Expr.ops,pow_succ]
    nlinarith

omit [CommRing R] in
theorem tree_depth (h : ℕ) (f : (Fin h → Bool) → Expr R I) (D : ℕ)
    (hf : ∀ b,depth (f b)≤D) : depth (tree h f)≤h+D := by
  induction h with
  | zero => simpa [tree] using hf Fin.elim0
  | succ h ih =>
    have hl := ih (fun x => f (Fin.cons false x)) (fun x => hf _)
    have hr := ih (fun x => f (Fin.cons true x)) (fun x => hf _)
    simp only [tree,depth]
    omega

variable [Fintype J]

noncomputable def leaf (f : J → Expr R I) (b : Fin (Nat.clog 2 (Fintype.card J)) → Bool) : Expr R I :=
  if h : FiniteThreshold.number b<Fintype.card J then
    f ((Fintype.equivFin J).symm ⟨FiniteThreshold.number b,h⟩) else .atom (.inr 1)

noncomputable def product (f : J → Expr R I) : Expr R I :=
  tree (Nat.clog 2 (Fintype.card J)) (leaf f)

theorem value (f : J → Expr R I) (q : R →+* S) (x : I → S) :
    (product f).evalMap q x=∏ j,(f j).evalMap q x := by
  rw [product,tree_value]
  have ht (b : Fin (Nat.clog 2 (Fintype.card J)) → Bool) :
      (leaf f b).evalMap q x=
      if h : FiniteThreshold.number b<Fintype.card J then
        (f ((Fintype.equivFin J).symm ⟨FiniteThreshold.number b,h⟩)).evalMap q x else 1 := by
    unfold leaf
    split_ifs <;> simp [Expr.evalMap,Wire.evalMap]
  simp_rw [ht]
  rw [Fintype.prod_dite]
  simp only [Finset.prod_const_one,mul_one]
  let h := (FiniteThreshold.thresholdEquiv (Nat.clog 2 (Fintype.card J)) (Fintype.card J)
    (Nat.le_pow_clog (by decide) _)).trans (Fintype.equivFin J).symm
  exact Fintype.prod_equiv h _ _ (fun _ => rfl)

theorem cost (f : J → Expr R I) (B : ℕ) (hf : ∀ j,(f j).ops≤B) :
    (product f).ops+1≤2^(Nat.clog 2 (Fintype.card J))*(B+1) := by
  apply tree_cost
  intro b
  unfold leaf
  split_ifs
  · exact hf _
  · exact Nat.zero_le _

theorem depth_bound (f : J → Expr R I) (D : ℕ) (hf : ∀ j,depth (f j)≤D) :
    depth (product f)≤Nat.clog 2 (Fintype.card J)+D := by
  apply tree_depth
  intro b
  unfold leaf
  split_ifs
  · exact hf _
  · exact Nat.zero_le _

theorem capacity (n : ℕ) : 2^(Nat.clog 2 n)≤2*(n+1) := by
  by_cases h : 1<n
  · have hp := Nat.pow_pred_clog_lt_self (b:=2) (by decide) h
    simp only [Nat.pred_eq_sub_one] at hp
    have hc : 0<Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by simpa using h)
    have he : Nat.clog 2 n=Nat.clog 2 n-1+1 := by omega
    rw [he,pow_succ]
    omega
  · have hc : Nat.clog 2 n=0 := Nat.eq_zero_of_le_zero
      ((Nat.clog_le_iff_le_pow (by decide)).mpr (by simpa using Nat.le_of_not_gt h))
    simp only [hc,pow_zero]
    omega

theorem linear_cost (f : J → Expr R I) (B : ℕ) (hf : ∀ j,(f j).ops≤B) :
    (product f).ops+1≤2*(Fintype.card J+1)*(B+1) :=
  (cost f B hf).trans (Nat.mul_le_mul_right _ (capacity _))

#print axioms value
#print axioms linear_cost
#print axioms depth_bound

end Paper7.BalancedProduct
