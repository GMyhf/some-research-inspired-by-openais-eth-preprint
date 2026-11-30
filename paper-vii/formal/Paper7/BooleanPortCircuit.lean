import Paper7.PortTableCircuit
import Paper7.CNFPortArity

namespace Paper7.BooleanPortCircuit

open PortPolynomial TreeDescent FiniteArithmetic HomogeneousCompilation DefinitionalCNF CNFCloning
open scoped BigOperators Classical

variable {E V R : Type} [Fintype E] [Fintype V] [CommRing R]

theorem boolean_side (owner : E → V) (table : ∀ v,(Port owner v → Bool) → R) :
    PortExpansion.side owner (fun v b => MvPolynomial.C (table v b))
      (fun e b => if b then MvPolynomial.X e else 1-MvPolynomial.X e)=side owner table := by
  simp only [PortExpansion.side,PortExpansion.localFactor,side,localPolynomial,
    BooleanSection.interpolate,map_sum,map_mul,BooleanSection.selector,map_prod,
    MvPolynomial.rename_C,apply_ite,map_sub,map_one,MvPolynomial.rename_X]
  apply Finset.prod_congr rfl
  intro v _
  apply Finset.sum_congr
  · ext b; simp
  · intro b _
    apply congrArg (MvPolynomial.C (table v b)*·)
    apply Finset.prod_congr
    · ext p; simp
    · intro p _; rfl

variable (F : CNF V)

abbrev Input := (V×Bool) ⊕ Position F

def marker (e : Position F) (b : Bool) : Expr R (Input F) :=
  if b then .atom (.inl (.inr e)) else .binary .add (.atom (.inr 1))
    (.binary .mul (.atom (.inr (-1))) (.atom (.inl (.inr e))))

noncomputable def sourceEntry (v : V) (x : Port (owner F) v → Bool) : Expr R (Input F) :=
  .binary .mul (.atom (.inr (BooleanTop.sign x)))
    (finiteSum (fun b : Bool => if ∀ e,x e=b then .atom (.inl (.inl (v,b))) else .atom (.inr 0)))

noncomputable def clauseEntry (c : Fin F.length) (x : Port (CNFPortNetwork.clauseEnd F) c → Bool) :
    Expr R (Input F) := .atom (.inr (CNFPortNetwork.clauseTable F c x))

noncomputable def expr : Expr R (Input F) := .binary .mul
  (PortTableCircuit.sideExpr (owner F) (sourceEntry F) (marker F))
  (PortTableCircuit.sideExpr (CNFPortNetwork.clauseEnd F) (clauseEntry F) (marker F))

omit [Fintype E] [Fintype V] in
theorem marker_cost (e : Position F) (b : Bool) : (marker (R:=R) F e b).ops≤2 := by
  cases b <;> simp [marker,Expr.ops]

omit [Fintype E] [Fintype V] in
theorem source_cost (v : V) (x : Port (owner F) v → Bool) :
    (sourceEntry (R:=R) F v x).ops≤3 := by
  simp only [sourceEntry,Expr.ops,finiteSum_ops]
  have hz (b : Bool) : (if ∀ e,x e=b then Expr.atom (.inl (.inl (v,b)))
      else Expr.atom (.inr (0:R)) : Expr R (Input F)).ops=0 := by split_ifs <;> rfl
  simp only [hz,Finset.sum_const_zero,Fintype.card_bool]
  omega

omit [Fintype E] in
theorem cost [DecidableEq V] (hc : ∀ c∈F,c.length≤3) (hv : ∀ v,occurrences F v≤3) :
    (expr (R:=R) F).compile.gates≤113*Fintype.card V+89*F.length+1 := by
  have hd := CNFPortNetwork.degree_three F hc hv
  have hl := PortTableCircuit.side_cost (owner F) (sourceEntry (R:=R) F) (marker F)
    3 3 2 (fun v => by simpa only [← Nat.card_eq_fintype_card] using hd.1 v)
      (source_cost F) (marker_cost F)
  have hr := PortTableCircuit.side_cost (CNFPortNetwork.clauseEnd F) (clauseEntry (R:=R) F) (marker F)
    3 0 2 (fun v => by simpa only [← Nat.card_eq_fintype_card] using hd.2 v)
      (fun _ _ => Nat.le_refl 0) (marker_cost F)
  simp only [Fintype.card_fin] at hr
  rw [Expr.compile_ops]
  change _+_+1≤_
  norm_num at hl hr
  omega

omit [Fintype E] in
theorem correct (U : V → Bool → R) :
    (expr F).compile.evalMap MvPolynomial.C
      (Sum.elim (fun z : V×Bool => MvPolynomial.C (U z.1 z.2)) MvPolynomial.X) ()=
      CNFPortNetwork.polynomial F U := by
  rw [expr_compile]
  simp only [expr,Expr.evalMap,Op.eval,PortTableCircuit.side_value]
  have hm (e : Position F) (b : Bool) :
      (marker (R:=R) F e b).evalMap MvPolynomial.C
        (Sum.elim (fun z : V×Bool => MvPolynomial.C (U z.1 z.2)) MvPolynomial.X)=
      if b then MvPolynomial.X e else 1-MvPolynomial.X e := by
    cases b <;> simp [marker,Expr.evalMap,Wire.evalMap,Op.eval,sub_eq_add_neg]
  have hs (v : V) (x : Port (owner F) v → Bool) :
      (sourceEntry (R:=R) F v x).evalMap MvPolynomial.C
        (Sum.elim (fun z : V×Bool => MvPolynomial.C (U z.1 z.2)) MvPolynomial.X)=
      MvPolynomial.C (signedTable (owner F) (WireCopies.table (owner F) U) v x) := by
    simp only [sourceEntry,Expr.evalMap,Wire.evalMap,Sum.elim_inr,Op.eval,
      MainScalar.finiteSum_map,signedTable,WireCopies.table,map_mul,map_sum]
    congr 1
    · congr 1
      unfold BooleanTop.sign
      apply Finset.prod_congr
      · ext p; simp
      · intro p _; rfl
    · apply Finset.sum_congr rfl
      intro b _
      split_ifs <;> simp [Expr.evalMap,Wire.evalMap]
  have hc' (c : Fin F.length) (x : Port (CNFPortNetwork.clauseEnd F) c → Bool) :
      (clauseEntry (R:=R) F c x).evalMap MvPolynomial.C
        (Sum.elim (fun z : V×Bool => MvPolynomial.C (U z.1 z.2)) MvPolynomial.X)=
      MvPolynomial.C (CNFPortNetwork.clauseTable F c x) := rfl
  simp only [hm,hs,hc',boolean_side,CNFPortNetwork.polynomial,product]

#print axioms boolean_side
#print axioms cost
#print axioms correct

end Paper7.BooleanPortCircuit
