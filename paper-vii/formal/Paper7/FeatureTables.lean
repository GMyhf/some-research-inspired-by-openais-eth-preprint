import Paper7.FiniteArithmetic
import Paper7.FeatureProgram

/-! Actual finite tables and edge-marginal circuits. The stored table has
one entry per context assignment, never one entry per global assignment. -/

namespace Paper7.FeatureTables

open TreeDescent FeatureMoments FiniteArithmetic
open scoped BigOperators

variable {B I R : Type} [DecidableEq B] [CommSemiring R]

abbrev Choice (S : Finset B) := ↥S.powerset

omit [DecidableEq B] in
theorem choice_card (S : Finset B) : Fintype.card (Choice S)=2^S.card := by
  simp [Choice]

def context (S : Finset B) (a : Choice S) : B → Bool := replace S a.val (fun _ => false)

def restrict (S : Finset B) (x : B → Bool) : Choice S :=
  ⟨S.filter (fun i => x i=true),Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩

theorem context_restrict (S : Finset B) (x : B → Bool) (i : B) (hi : i∈S) :
    context S (restrict S x) i=x i := by
  cases hx : x i <;> simp [context,restrict,replace,hi,hx]

omit [CommSemiring R] in
theorem restrict_value (S : Finset B) (f : (B → Bool) → R) (hf : Depends S f)
    (x : B → Bool) : f (context S (restrict S x))=f x :=
  hf _ _ (context_restrict S x)

omit [DecidableEq B] in
theorem sum_choice (S : Finset B) (f : Finset B → R) :
    (∑ a : Choice S, f a.val)=∑ a∈S.powerset, f a := by
  exact Finset.sum_coe_sort S.powerset f

noncomputable def marks (pins : B × Bool → I) (S a : Finset B) : Expr R I :=
  finiteProd (fun i : ↥S => .atom (.inl (pins (i.val,decide (i.val∈a)))))

noncomputable def taus (pins : B × Bool → I) (S : Finset B) : Expr R I :=
  finiteProd (fun i : ↥S => .binary .add (.atom (.inl (pins (i.val,true))))
    (.atom (.inl (pins (i.val,false)))))

theorem marks_value (pins : B × Bool → I) (S a : Finset B) (x : I → R) :
    exprValue x (marks pins S a)=weight (x ∘ pins) S a := by
  rw [marks,finiteProd_value]
  simp only [exprValue,Sum.elim_inl,weight,Function.comp_apply]
  exact Finset.prod_coe_sort S (fun i => x (pins (i,decide (i∈a))))

omit [DecidableEq B] in
theorem taus_value (pins : B × Bool → I) (S : Finset B) (x : I → R) :
    exprValue x (taus pins S)=tau (x ∘ pins) S := by
  rw [taus,finiteProd_value]
  simp only [exprValue,Sum.elim_inl,operation,tau,Function.comp_apply]
  exact Finset.prod_coe_sort S (fun i => x (pins (i,true))+x (pins (i,false)))

theorem marks_ops (pins : B × Bool → I) (S a : Finset B) :
    (marks (R:=R) pins S a).ops=S.card := by
  simp [marks,finiteProd_ops,Expr.ops]

omit [DecidableEq B] in
theorem taus_ops (pins : B × Bool → I) (S : Finset B) :
    (taus (R:=R) pins S).ops=2*S.card := by
  simp [taus,finiteProd_ops,Expr.ops]; omega

noncomputable def edgeExpr (pins : B × Bool → I) (C E : Finset B)
    (old : Choice C → I) (a : Choice E) : Expr R I :=
  finiteSum (fun b : Choice (C\E) =>
    .binary .mul (marks pins (C\E) b.val)
      (.atom (.inl (old (restrict C (replace (C\E) b.val (context E a)))))))

theorem edgeExpr_ops (pins : B × Bool → I) (C E : Finset B)
    (old : Choice C → I) (a : Choice E) :
    (edgeExpr (R:=R) pins C E old a).ops=2^(C\E).card*((C\E).card+2) := by
  simp only [edgeExpr,finiteSum_ops,Expr.ops,marks_ops,add_zero]
  simp only [Finset.sum_const,Finset.card_univ,choice_card,smul_eq_mul]
  ring

theorem edgeExpr_value (pins : B × Bool → I) (S C E : Finset B)
    (hCS : C⊆S) (hEC : E⊆C) (old : Choice C → I) (a : Choice E)
    (x : I → R) (f : (B → Bool) → R) (hf : Depends S f)
    (hold : ∀ b, x (old b)=marginal (x ∘ pins) S C f (context C b)) :
    exprValue x (edgeExpr pins C E old a)=marginal (x ∘ pins) S E f (context E a) := by
  rw [edgeExpr,finiteSum_value]
  simp only [exprValue,operation,Sum.elim_inl,marks_value,hold]
  have hd := marginal_depends (x ∘ pins) S C f hf
  simp_rw [restrict_value C _ hd]
  rw [sum_choice (C\E) (fun b => weight (x ∘ pins) (C\E) b*
    marginal (x ∘ pins) S C f (replace (C\E) b (context E a)))]
  change sumOut (x ∘ pins) (C\E) (marginal (x ∘ pins) S C f) (context E a)=_
  rw [marginal_nested (x ∘ pins) S C E hCS hEC]

noncomputable def edgeCircuit {d : ℕ} (pins : B × Bool → I) (C E : Finset B)
    (old : Fin d → Choice C → I) : Circuit R I (Fin d × Choice E) :=
  collect (fun z => edgeExpr pins C E (old z.1) z.2)

theorem edgeCircuit_value {d : ℕ} (pins : B × Bool → I) (S C E : Finset B)
    (hCS : C⊆S) (hEC : E⊆C) (old : Fin d → Choice C → I)
    (x : I → R) (f : Fin d → (B → Bool) → R) (hf : ∀ j, Depends S (f j))
    (hold : ∀ j b, x (old j b)=marginal (x ∘ pins) S C (f j) (context C b))
    (j : Fin d) (a : Choice E) :
    evaluate (edgeCircuit pins C E old) x (j,a)=
      marginal (x ∘ pins) S E (f j) (context E a) := by
  rw [edgeCircuit,collect_value]
  exact edgeExpr_value pins S C E hCS hEC (old j) a x (f j) (hf j) (hold j)

theorem edgeCircuit_cost {d : ℕ} (pins : B × Bool → I) (C E : Finset B)
    (hEC : E⊆C) (old : Fin d → Choice C → I) :
    (edgeCircuit (R:=R) pins C E old).gates≤d*2^C.card*(C.card+2) := by
  rw [edgeCircuit,collect_ops]
  simp only [edgeExpr_ops]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    choice_card,smul_eq_mul]
  have he := Finset.card_sdiff_add_card_eq_card hEC
  have hp : 2^E.card*2^(C\E).card=2^C.card := by
    rw [← pow_add]
    congr 1
    omega
  calc
    d*2^E.card*(2^(C\E).card*((C\E).card+2))=
        d*(2^E.card*2^(C\E).card)*((C\E).card+2) := by ring
    _=d*2^C.card*((C\E).card+2) := by rw [hp]
    _≤d*2^C.card*(C.card+2) := Nat.mul_le_mul_left _ (by omega)

#print axioms edgeExpr_value
#print axioms edgeCircuit_value
#print axioms edgeCircuit_cost

end Paper7.FeatureTables
