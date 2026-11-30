import Paper7.BalancedProduct
import Paper7.GridCNFCircuit

namespace Paper7.BalancedPorts

open TreeDescent FiniteArithmetic HomogeneousCompilation BalancedProduct PortPolynomial DefinitionalCNF CNFCloning
open scoped BigOperators Classical

variable {V R S : Type} [Fintype V] [CommRing R] [CommRing S] (F : CNF V)

noncomputable def boolFactor : V⊕Fin F.length → Expr R (BooleanPortCircuit.Input F) :=
  Sum.elim
    (fun v => PortTableCircuit.localExpr (owner F) v (BooleanPortCircuit.sourceEntry F v) (BooleanPortCircuit.marker F))
    (fun c => PortTableCircuit.localExpr (CNFPortNetwork.clauseEnd F) c
      (BooleanPortCircuit.clauseEntry F c) (BooleanPortCircuit.marker F))

noncomputable def boolean : Expr R (BooleanPortCircuit.Input F) := product (boolFactor F)

theorem boolean_value (q : R →+* S) (x : BooleanPortCircuit.Input F → S) :
    (boolean F).evalMap q x=(BooleanPortCircuit.expr F).evalMap q x := by
  rw [boolean,BalancedProduct.value,Fintype.prod_sum_type]
  simp only [boolFactor,Sum.elim_inl,Sum.elim_inr,BooleanPortCircuit.expr,Expr.evalMap,Op.eval,
    PortTableCircuit.sideExpr,MainScalar.finiteProd_map]

theorem local_bound {E W J : Type} [Fintype E] (owner : E → W) (v : W)
    (entry : (Port owner v → Bool) → Expr R J) (basis : E → Bool → Expr R J)
    (a b : ℕ) (hd : Fintype.card (Port owner v)≤3)
    (he : ∀ x,(entry x).ops≤a) (hb : ∀ e x,(basis e x).ops≤b) :
    (PortTableCircuit.localExpr owner v entry basis).ops≤8*(3*(b+1)+a+2) := by
  apply (PortTableCircuit.local_cost owner v entry basis a b he hb).trans
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd)
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right (b+1) hd) a) 2)

omit [Fintype V] in
theorem boolFactor_bound [DecidableEq V] (hc : ∀ c∈F,c.length≤3) (hv : ∀ v,occurrences F v≤3)
    (a : V⊕Fin F.length) : (boolFactor (R:=R) F a).ops≤112 := by
  have hd := CNFPortNetwork.degree_three F hc hv
  cases a with
  | inl v =>
    exact local_bound _ _ _ _ 3 2 (by simpa only [← Nat.card_eq_fintype_card] using hd.1 v)
      (BooleanPortCircuit.source_cost F v) (BooleanPortCircuit.marker_cost F)
  | inr c =>
    exact (local_bound (CNFPortNetwork.clauseEnd F) c (BooleanPortCircuit.clauseEntry (R:=R) F c)
      (BooleanPortCircuit.marker F) 0 2 (by simpa only [← Nat.card_eq_fintype_card] using hd.2 c)
      (fun _ => Nat.le_refl 0) (BooleanPortCircuit.marker_cost F)).trans (by decide)

theorem boolean_size [DecidableEq V] (hc : ∀ c∈F,c.length≤3) (hv : ∀ v,occurrences F v≤3) :
    (boolean (R:=R) F).ops+1≤226*(Fintype.card V+F.length+1) := by
  have h := linear_cost (boolFactor (R:=R) F) 112 (boolFactor_bound F hc hv)
  simp only [Fintype.card_sum,Fintype.card_fin,Nat.reduceAdd] at h
  change (product (boolFactor (R:=R) F)).ops+1≤_
  omega

theorem boolean_depth [DecidableEq V] (hc : ∀ c∈F,c.length≤3) (hv : ∀ v,occurrences F v≤3) :
    depth (boolean (R:=R) F)≤Nat.clog 2 (Fintype.card V+F.length)+112 := by
  have h := depth_bound (boolFactor (R:=R) F) 112
    (fun a => (depth_le_ops _).trans (boolFactor_bound F hc hv a))
  simpa only [boolean,Fintype.card_sum,Fintype.card_fin] using h

noncomputable def gridFactor (c : R) : V⊕Fin F.length → Expr R (GridCNFCircuit.Augmented F) :=
  Sum.elim
    (fun v => PortTableCircuit.localExpr (owner F) v (GridCNFCircuit.sourceEntry F v) (GridCNFCircuit.left F))
    (fun j => PortTableCircuit.localExpr (CNFPortNetwork.clauseEnd F) j
      (GridCNFCircuit.clauseEntry F j) (GridCNFCircuit.right F c))

noncomputable def grid (c : R) : Expr R (GridCNFCircuit.Augmented F) := product (gridFactor F c)

theorem grid_value (q : R →+* S) (x : GridCNFCircuit.Augmented F → S) (c : R) :
    (grid F c).evalMap q x=(GridCNFCircuit.expr F c).evalMap q x := by
  rw [grid,BalancedProduct.value,Fintype.prod_sum_type]
  simp only [gridFactor,Sum.elim_inl,Sum.elim_inr,GridCNFCircuit.expr,Expr.evalMap,Op.eval,
    PortTableCircuit.sideExpr,MainScalar.finiteProd_map]

omit [Fintype V] in
theorem gridFactor_bound [DecidableEq V] (hc : ∀ c∈F,c.length≤3) (hv : ∀ v,occurrences F v≤3)
    (c : R) (a : V⊕Fin F.length) : (gridFactor F c a).ops≤88 := by
  have hd := CNFPortNetwork.degree_three F hc hv
  cases a with
  | inl v =>
    exact (local_bound _ _ _ _ 2 0 (by simpa only [← Nat.card_eq_fintype_card] using hd.1 v)
      (GridCNFCircuit.source_cost F v) (GridCNFCircuit.left_cost F)).trans (by decide)
  | inr j =>
    exact local_bound _ _ _ _ 0 2 (by simpa only [← Nat.card_eq_fintype_card] using hd.2 j)
      (fun _ => Nat.le_refl 0) (GridCNFCircuit.right_cost F c)

theorem grid_size [DecidableEq V] (hc : ∀ c∈F,c.length≤3) (hv : ∀ v,occurrences F v≤3) (c : R) :
    (grid F c).ops+1≤178*(Fintype.card V+F.length+1) := by
  have h := linear_cost (gridFactor F c) 88 (gridFactor_bound F hc hv c)
  simp only [Fintype.card_sum,Fintype.card_fin,Nat.reduceAdd] at h
  change (product (gridFactor F c)).ops+1≤_
  omega

#print axioms boolean_value
#print axioms boolean_size
#print axioms boolean_depth
#print axioms grid_value
#print axioms grid_size

end Paper7.BalancedPorts
