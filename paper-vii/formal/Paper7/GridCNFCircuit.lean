import Paper7.BooleanPortCircuit
import Paper7.GridNetworkDegree
import Paper7.PowerCircuit

namespace Paper7.GridCNFCircuit

open PortPolynomial TreeDescent FiniteArithmetic HomogeneousCompilation DefinitionalCNF CNFCloning
open scoped BigOperators Classical

variable {V R : Type} [Fintype V] [CommRing R] (F : CNF V)

abbrev Input := BooleanPortCircuit.Input F
abbrev Augmented := Input F ⊕ Position F

def left (e : Position F) (b : Bool) : Expr R (Augmented F) :=
  if b then .atom (.inl (.inl (.inr e))) else .atom (.inr 1)

def right (c : R) (e : Position F) (b : Bool) : Expr R (Augmented F) :=
  if b then .atom (.inl (.inr e)) else .binary .mul (.atom (.inl (.inr e)))
    (.binary .add (.atom (.inl (.inl (.inr e)))) (.atom (.inr c)))

noncomputable def sourceEntry (v : V) (x : Port (owner F) v → Bool) : Expr R (Augmented F) :=
  finiteSum (fun b : Bool => if ∀ e,x e=b then .atom (.inl (.inl (.inl (v,b)))) else .atom (.inr 0))

noncomputable def clauseEntry (c : Fin F.length) (x : Port (CNFPortNetwork.clauseEnd F) c → Bool) :
    Expr R (Augmented F) := .atom (.inr (CNFPortNetwork.clauseTable F c x))

noncomputable def expr (c : R) : Expr R (Augmented F) := .binary .mul
  (PortTableCircuit.sideExpr (owner F) (sourceEntry F) (left F))
  (PortTableCircuit.sideExpr (CNFPortNetwork.clauseEnd F) (clauseEntry F) (right F c))

noncomputable def circuit (k : ℕ) (c : R) : Circuit R (Input F) Unit :=
  .seq (.par (.wiring (fun i => .inl i)) (PowerCircuit.all (k-2) (fun e : Position F => Sum.inr e)))
    (expr F c).compile

omit [Fintype V] in
theorem left_cost (e : Position F) (b : Bool) : (left (R:=R) F e b).ops≤0 := by
  cases b <;> simp [left,Expr.ops]

omit [Fintype V] [CommRing R] in
theorem right_cost (c : R) (e : Position F) (b : Bool) : (right F c e b).ops≤2 := by
  cases b <;> simp [right,Expr.ops]

omit [Fintype V] in
theorem source_cost (v : V) (x : Port (owner F) v → Bool) :
    (sourceEntry (R:=R) F v x).ops≤2 := by
  rw [sourceEntry,finiteSum_ops]
  have hz (b : Bool) : (if ∀ e,x e=b then Expr.atom (.inl (.inl (.inl (v,b))))
      else Expr.atom (.inr (0:R)) : Expr R (Augmented F)).ops=0 := by split_ifs <;> rfl
  simp only [hz,Finset.sum_const_zero,Fintype.card_bool,zero_add,le_refl]

theorem expr_cost [DecidableEq V] (hc : ∀ c∈F,c.length≤3) (hv : ∀ v,occurrences F v≤3) (c : R) :
    (expr F c).ops≤57*Fintype.card V+89*F.length+1 := by
  have hd := CNFPortNetwork.degree_three F hc hv
  have hl := PortTableCircuit.side_cost (owner F) (sourceEntry (R:=R) F) (left F)
    3 2 0 (fun v => by simpa only [← Nat.card_eq_fintype_card] using hd.1 v)
      (source_cost F) (left_cost F)
  have hr := PortTableCircuit.side_cost (CNFPortNetwork.clauseEnd F) (clauseEntry (R:=R) F) (right F c)
    3 0 2 (fun v => by simpa only [← Nat.card_eq_fintype_card] using hd.2 v)
      (fun _ _ => Nat.le_refl 0) (right_cost F c)
  simp only [Fintype.card_fin] at hr
  change _+_+1≤_
  norm_num at hl hr
  omega

theorem cost [DecidableEq V] (hc : ∀ c∈F,c.length≤3) (hv : ∀ v,occurrences F v≤3) (k : ℕ) (c : R) :
    (circuit F k c).gates≤2*Fintype.card (Position F)*(k-2).size+
      57*Fintype.card V+89*F.length+1 := by
  have hp := PowerCircuit.all_cost (R:=R) (k-2) (fun e : Position F => (Sum.inr e : Input F))
  have he := expr_cost F hc hv c
  simp only [circuit,Circuit.gates,Expr.compile_ops,zero_add]
  nlinarith

theorem correct [Nontrivial R] {k : ℕ} (node : Fin k → R) (U : V → Bool → R) :
    (circuit F k ((GridInterpolation.vanishing node).coeff (k-1))).evalMap MvPolynomial.C
      (Sum.elim (fun z : V×Bool => MvPolynomial.C (U z.1 z.2)) MvPolynomial.X) ()=
      GridNetwork.polynomial node (owner F) (CNFPortNetwork.clauseEnd F)
        (WireCopies.table (owner F) U) (CNFPortNetwork.clauseTable F) := by
  let inp : Input F → MvPolynomial (Position F) R :=
    Sum.elim (fun z : V×Bool => MvPolynomial.C (U z.1 z.2)) MvPolynomial.X
  let aug : Augmented F → MvPolynomial (Position F) R :=
    Sum.elim inp (fun e => MvPolynomial.X e^(k-2))
  have pre : ((Circuit.par (.wiring (fun i => .inl i))
      (PowerCircuit.all (k-2) (fun e : Position F => (Sum.inr e : Input F)))).evalMap MvPolynomial.C inp)=aug := by
    funext a
    cases a with
    | inl i => rfl
    | inr e => exact PowerCircuit.all_value MvPolynomial.C (k-2) _ inp e
  change (expr F _).compile.evalMap MvPolynomial.C _ ()=_
  rw [pre,expr_compile]
  have hl (e : Position F) (b : Bool) : (left (R:=R) F e b).evalMap MvPolynomial.C aug=
      UnivariatePort.embed e (GridDualPair.left b) := by
    cases b <;> simp [left,GridDualPair.left,Expr.evalMap,Wire.evalMap,aug,inp]
  have hr (e : Position F) (b : Bool) :
      (right F ((GridInterpolation.vanishing node).coeff (k-1)) e b).evalMap MvPolynomial.C aug=
      UnivariatePort.embed e (GridDualPair.right (GridInterpolation.vanishing node) b) := by
    cases b <;> simp [right,GridDualPair.right,GridInterpolation.vanishing_degree,
      Expr.evalMap,Wire.evalMap,Op.eval,aug,inp]
  have hs (v : V) (x : Port (owner F) v → Bool) :
      (sourceEntry (R:=R) F v x).evalMap MvPolynomial.C aug=
      MvPolynomial.C (WireCopies.table (owner F) U v x) := by
    simp only [sourceEntry,MainScalar.finiteSum_map,WireCopies.table,map_sum]
    apply Finset.sum_congr rfl
    intro b _
    split_ifs <;> simp [Expr.evalMap,Wire.evalMap,aug,inp]
  have hc (c : Fin F.length) (x : Port (CNFPortNetwork.clauseEnd F) c → Bool) :
      (clauseEntry (R:=R) F c x).evalMap MvPolynomial.C aug=
      MvPolynomial.C (CNFPortNetwork.clauseTable F c x) := rfl
  simp only [expr,Expr.evalMap,Op.eval,PortTableCircuit.side_value,hl,hr,hs,hc,GridNetwork.polynomial]

#print axioms cost
#print axioms correct

end Paper7.GridCNFCircuit
