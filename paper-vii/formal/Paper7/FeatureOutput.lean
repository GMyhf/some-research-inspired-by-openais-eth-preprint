import Paper7.FeatureCompilerCost

namespace Paper7.FeatureTables

open FeatureMoments
open scoped BigOperators

variable {B R : Type} [DecidableEq B] [Fintype B] [CommSemiring R]

omit [Fintype B] in
theorem restrict_context (S : Finset B) (a : Choice S) : restrict S (context S a)=a := by
  apply Subtype.ext
  ext i
  have ha : i∈a.val → i∈S := fun h => Finset.mem_powerset.mp a.property h
  simp only [restrict,Finset.mem_filter,context,replace]
  by_cases hi : i∈S <;> simp_all

def assignmentEquiv : Choice (Finset.univ : Finset B) ≃ (B → Bool) where
  toFun := context Finset.univ
  invFun := restrict Finset.univ
  left_inv := restrict_context Finset.univ
  right_inv x := funext fun i => context_restrict Finset.univ x i (Finset.mem_univ i)

theorem full_sum (U : B × Bool → R) (f : (B → Bool) → R) :
    sumOut U Finset.univ f (fun _ => false)=∑ x : B → Bool, (∏ i, U (i,x i))*f x := by
  change (∑ a∈Finset.univ.powerset, weight U Finset.univ a*f (replace Finset.univ a (fun _ => false)))=_
  rw [← sum_choice Finset.univ (fun a => weight U Finset.univ a*f (replace Finset.univ a (fun _ => false)))]
  have h := Equiv.sum_comp (assignmentEquiv (B:=B)) (fun x => (∏ i, U (i,x i))*f x)
  convert h using 1
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  simp [weight,assignmentEquiv,context,replace]

end Paper7.FeatureTables

namespace Paper7.FeatureCompiler

open SharedCircuit TreeDescent FeatureMoments FeatureTables FiniteArithmetic
open FeatureProgram FeatureContexts FeatureCost
open scoped BigOperators

variable {B R : Type} [DecidableEq B] [Fintype B] [CommSemiring R] {d : ℕ}

def emptyChoice : Choice (∅ : Finset B) := ⟨∅,by simp⟩

noncomputable def finishExpr {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (C : Fin n → Finset B) (out : Fin n) (j : Fin d) : Expr R (State d C) :=
  .binary .mul (taus (pin C) (Finset.univ\supports (erase p) out))
    (edgeExpr (pin C) (C out) ∅ (table C out j) emptyChoice)

theorem finishExpr_value {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (C : Fin n → Finset B) (out : Fin n) (j : Fin d)
    (hC : C out⊆supports (erase p) out) (U : B × Bool → R) :
    exprValue (state p C U) (finishExpr p C out j)=
      ∑ x : B → Bool, (∏ i, U (i,x i))*values p x out j := by
  have hE := edgeExpr_value (pin C) (supports (erase p) out) (C out) ∅ hC
    (Finset.empty_subset _) (table C out j) emptyChoice (state p C U)
    (fun x => values p x out j) (value_depends p out j) (fun _ => rfl)
  change exprValue (state p C U) (taus (pin C) (Finset.univ\supports (erase p) out))*
    exprValue (state p C U) (edgeExpr (pin C) (C out) ∅ (table C out j) emptyChoice)=_
  rw [taus_value,hE]
  have hA := congrFun (affine_child U Finset.univ (supports (erase p) out) ∅
    (Finset.subset_univ _) (fun x => values p x out j) (value_depends p out j)) (fun _ => false)
  simp only [Finset.empty_union,Finset.empty_inter,marginal,Finset.sdiff_empty] at hA
  rw [← full_sum U (fun x => values p x out j),hA]
  have hpins : state p C U ∘ pin C=U := rfl
  have hctx : context (∅ : Finset B) emptyChoice=(fun _ => false) := by
    funext i
    simp [context,replace]
  rw [hpins,marginal,Finset.sdiff_empty,hctx]

noncomputable def weighted {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (out : Fin n) (j : Fin d) : Circuit R (B × Bool) Unit :=
  .seq (compile p (emptyContexts (erase p)))
    (finishExpr p (emptyContexts (erase p)) out j).compile

theorem weighted_correct {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (out : Fin n) (j : Fin d) (U : B × Bool → R) :
    evaluate (weighted p out j) U ()=
      ∑ x : B → Bool, (∏ i, U (i,x i))*values p x out j := by
  change evaluate (finishExpr p (emptyContexts (erase p)) out j).compile
    (evaluate (compile p (emptyContexts (erase p))) U) ()=_
  rw [computed_contexts_correct,compiled_expr]
  exact finishExpr_value p _ out j (emptyContexts_subset (erase p) out) U

theorem finishExpr_cost {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (C : Fin n → Finset B) (out : Fin n) (j : Fin d) {w : ℕ} (hw : (C out).card≤w) :
    (finishExpr p C out j).ops≤charge (Fintype.card B) d w := by
  let r := Fintype.card B
  let c := (C out).card
  have hr : c≤r := Finset.card_le_univ _
  have ht : (Finset.univ\supports (erase p) out).card≤r := Finset.card_le_univ _
  have he : 2^c≤2^w := Nat.pow_le_pow_right (by decide) hw
  have hedge : 2^c*(c+2)≤2*(r+1)*2^w := by
    calc
      _≤2^w*(2*(r+1)) := Nat.mul_le_mul he (by omega)
      _=_ := by ring
  have hsmall : 2*r+1≤3*(r+1)*2^w := by
    calc
      _≤3*(r+1) := by omega
      _≤3*(r+1)*2^w := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos w)
  simp only [finishExpr,Expr.ops,taus_ops,edgeExpr_ops,Finset.sdiff_empty]
  calc
    _≤5*(r+1)*2^w := by nlinarith only [hedge,hsmall,ht]
    _≤16*(r+1)*2^w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 5≤16))
    _≤(16*(r+1)*(d+1)^3)*2^w := Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0<d+1)))
    _=charge r d w := rfl

theorem weighted_cost {n : ℕ} (p : Program (FeatureProgram.Gate B R d) n)
    (out : Fin n) (j : Fin d) :
    (weighted p out j).gates≤16*(n+1)*(Fintype.card B+1)*(d+1)^3*2^(width (erase p)) := by
  have h1 := computed_contexts_cost p
  have h2 := finishExpr_cost p (emptyContexts (erase p)) out j (context_le_width (erase p) out)
  simp only [weighted,Circuit.gates,Expr.compile_ops]
  calc
    _≤n*charge (Fintype.card B) d (width (erase p))+charge (Fintype.card B) d (width (erase p)) :=
      Nat.add_le_add h1 h2
    _=_ := by unfold charge; ring

#print axioms finishExpr_value
#print axioms weighted_correct
#print axioms weighted_cost

end Paper7.FeatureCompiler
