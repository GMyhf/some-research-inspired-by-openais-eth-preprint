import Paper7.FinitePrecisionProductWords
import Paper7.FiniteArithmeticMap

/-! Actual shared marginal and dot-product circuit. Pinned sums enumerate
only their own fiber. Summing their charges over the labels visits each
table entry once for each port. -/

namespace Paper7.ProductContraction

open TreeDescent FiniteArithmetic
open scoped BigOperators

variable {E V L U A R I : Type} [Fintype E] [Fintype V] [Fintype L] [Fintype U] [Fintype A]
  [DecidableEq E] [DecidableEq V] [DecidableEq L] [DecidableEq U] [DecidableEq A] [CommSemiring R]

abbrev Raw (k : E→V) (A : Type) := (v : V) × (Ports k v→A)
abbrev Features (k : E→V) (A : Type) := V ⊕ ((v : V) × (Ports k v × A))

def featureValue (k : E→V) (T : Tables k A R) : Features k A→R
  | .inl v => total (T v)
  | .inr ⟨v,i,a⟩ => marginal (T v) i a

noncomputable def featureExpr (k : E→V) (put : Raw k A→I) : Features k A→Expr R I
  | .inl v => finiteSum (fun x : Ports k v→A=>.atom (.inl (put ⟨v,x⟩)))
  | .inr ⟨v,i,a⟩ => finiteSum (fun x : {x : Ports k v→A // x i=a}=>.atom (.inl (put ⟨v,x.val⟩)))

omit [Fintype V] in
theorem feature_value (k : E→V) (put : Raw k A→I) (x : I→R) (o : Features k A) :
    exprValue x (featureExpr k put o)=featureValue k (fun v z=>x (put ⟨v,z⟩)) o := by
  rcases o with v|⟨v,i,a⟩
  · simp [featureExpr,finiteSum_value,exprValue,featureValue,total]
  · simp only [featureExpr,finiteSum_value,exprValue,Sum.elim_inl,featureValue,marginal]
    rw [←Finset.sum_filter]
    let s := Finset.univ.filter (fun z : Ports k v→A=>z i=a)
    have h (z : Ports k v→A) : z∈s ↔ z i=a := by simp [s]
    exact (Finset.sum_subtype s h (fun z=>x (put ⟨v,z⟩))).symm

def sideWork (k : E→V) (A : Type) [Fintype A] := ∑v,
  (1+Fintype.card (Ports k v))*(Fintype.card A)^(Fintype.card (Ports k v))

private theorem fiber_count {J : Type} [Fintype J] [DecidableEq J] (i : J) :
    (∑ a : A,Fintype.card {x : J→A // x i=a})=(Fintype.card A)^(Fintype.card J) := by
  rw [←Fintype.card_sigma,←Fintype.card_fun]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv (fun x : J→A=>x i))

theorem side_work (k : E→V) (put : Raw k A→I) :
    (collect (featureExpr (R:=R) k put)).gates=sideWork k A := by
  rw [collect_ops,Fintype.sum_sum_type,Fintype.sum_sigma]
  simp only [featureExpr,finiteSum_ops,Expr.ops,Finset.sum_const_zero,zero_add,Fintype.card_fun,
    Fintype.sum_prod_type]
  simp_rw [fiber_count]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sideWork,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros;simp only [Nat.cast_id];ring

noncomputable def sidePower (k : E→V) (put : Features k A→I) : Expr R I :=
  finiteProd (fun v=>finiteProd fun _ : Fin (Fintype.card (Ports k v)-1)=>
    .atom (.inl (put (.inl v))))

omit [Fintype A] [DecidableEq E] [DecidableEq A] in
theorem power_value (k : E→V) (put : Features k A→I) (x : I→R) :
    exprValue x (sidePower k put)=∏v,(x (put (.inl v)))^(Fintype.card (Ports k v)-1) := by
  simp [sidePower,finiteProd_value,exprValue]

omit [Fintype A] [DecidableEq E] [DecidableEq A] in
theorem power_cost (k : E→V) (put : Features k A→I) :
    (sidePower (R:=R) k put).ops=sideLoss k+Fintype.card V := by
  simp [sidePower,finiteProd_ops,Expr.ops,sideLoss]

abbrev RawPair (l : E→L) (u : E→U) (A : Type) := Raw l A ⊕ Raw u A
abbrev FeaturePair (l : E→L) (u : E→U) (A : Type) := Features l A ⊕ Features u A

noncomputable def edgeExpression (l : E→L) (u : E→U) : Expr R (FeaturePair l u A) :=
  finiteProd (fun i=>finiteSum (fun a=>.binary .mul
    (.atom (.inl (.inl (.inr ⟨l i,⟨i,rfl⟩,a⟩))))
    (.atom (.inl (.inr (.inr ⟨u i,⟨i,rfl⟩,a⟩))))))

noncomputable def denExpression (l : E→L) (u : E→U) : Expr R (FeaturePair l u A) :=
  .binary .mul (sidePower l Sum.inl) (sidePower u Sum.inr)

noncomputable def pairCircuit (l : E→L) (u : E→U) : Circuit R (RawPair l u A) Bool :=
  .seq (.par (collect (featureExpr l Sum.inl)) (collect (featureExpr u Sum.inr)))
    (.seq (.par (edgeExpression l u).compile (denExpression l u).compile)
      (.wiring fun q=>if q then .inl (.inr ()) else .inl (.inl ())))

def rawValue (l : E→L) (u : E→U) (T : Tables l A R) (W : Tables u A R) : RawPair l u A→R :=
  Sum.elim (fun z=>T z.1 z.2) (fun z=>W z.1 z.2)

theorem pairCircuit_correct (l : E→L) (u : E→U) (T : Tables l A R) (W : Tables u A R) :
    evaluate (pairCircuit l u) (rawValue l u T W)=
      (fun q=>if q then denominator l u T W else numerator l u T W) := by
  let x := rawValue l u T W
  let wires := Sum.elim (featureValue l T) (featureValue u W)
  have h : evaluate (.par (collect (featureExpr l Sum.inl)) (collect (featureExpr u Sum.inr))) x=wires := by
    funext j;cases j with
    | inl j => exact (collect_value _ _ _).trans (feature_value l Sum.inl x j)
    | inr j => exact (collect_value _ _ _).trans (feature_value u Sum.inr x j)
  funext q
  cases q with
  | false =>
    change evaluate (edgeExpression l u).compile _ ()=numerator l u T W
    rw [h,compiled_expr]
    simp [edgeExpression,finiteSum_value,finiteProd_value,exprValue,operation,wires,featureValue,numerator,portMarginal]
  | true =>
    change evaluate (denExpression l u).compile _ ()=denominator l u T W
    rw [h,compiled_expr]
    simp [denExpression,exprValue,operation,power_value,wires,featureValue,sideDen,denominator]

theorem pairCircuit_cost (l : E→L) (u : E→U) (hl : ∀v,0<Fintype.card (Ports l v))
    (hu : ∀v,0<Fintype.card (Ports u v)) :
    (pairCircuit (A:=A) (R:=R) l u).gates =
      sideWork l A+sideWork u A+(2*Fintype.card A+3)*Fintype.card E+1 := by
  have hL := loss_count l hl
  have hU := loss_count u hu
  simp only [pairCircuit,Circuit.gates,side_work,Expr.compile_ops,add_zero,
    denExpression,Expr.ops,power_cost,edgeExpression,finiteProd_ops,finiteSum_ops,
    zero_add,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,hL,hU,Nat.cast_id]
  ring

#print axioms side_work
#print axioms pairCircuit_correct
#print axioms pairCircuit_cost

end Paper7.ProductContraction
