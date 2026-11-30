import Paper7.AlgebraPermissionScopeSmoothing
import Paper7.AlgebraPermissionExpressionProgram

/-! Explicit positive expressions on the marked inputs and earlier
registers for every original DNNF node and for the missing root scope. -/
namespace Paper7.PermissionDNNFSyntax
open Finset TreeDescent MvPolynomial DNNF PermissionPositiveCircuit PermissionWeightedScope PermissionScopeSmoothing
open scoped Classical BigOperators
noncomputable section
variable {V J:Type}[DecidableEq V](w:V→Bool→Option J){t:ℕ}
abbrev E (J:Type)(t:ℕ):=Expr ℚ (J⊕Fin t)
def wt (v:V)(b:Bool):E J t:=(w v b).elim (.atom (.inr 1)) (fun j=>.atom (.inl (.inl j)))
def reg (j:Fin t):E J t:=.atom (.inl (.inr j))
def product:List V→E J t
  | []=>.atom (.inr 1)
  | v::xs=>.binary .mul (.binary .add (wt w v false) (wt w v true)) (product xs)
def extend (j:Fin t)(S T:Finset V):E J t:=.binary .mul (reg j) (product w (T\S).toList)
def gateExpr {g:ℕ}(D:DAG V g)(i:Fin g):E J i.val:=
  match D.node i with
  | .lit v b=>wt w v b
  | .const b=>.atom (.inr (if b then 1 else 0))
  | .branch true f=>.binary .mul (reg (f false)) (reg (f true))
  | .branch false f=>.binary .add (extend w (f false) (D.scope (down i (f false))) (D.scope i))
      (extend w (f true) (D.scope (down i (f true))) (D.scope i))

omit [DecidableEq V] in
theorem wt_ (v:V)(b:Bool)(old:Fin t→QPoly J):
    (wt w v b).evalMap C (Sum.elim X old)=atom w v b ∧ expr (wt (t:=t) w v b) ∧ (wt (t:=t) w v b).ops=0:=by
  cases h:w v b <;> simp only [wt,atom,h,Option.elim_none,Option.elim_some,Expr.evalMap,Wire.evalMap,
    Expr.ops,expr,wire,Sum.elim_inl,Sum.elim_inr,map_one] <;> norm_num
omit [DecidableEq V] in
theorem product_ (xs:List V)(old:Fin t→QPoly J):
    (product w xs).evalMap C (Sum.elim X old)=(xs.map (fun v=>atom w v false+atom w v true)).prod ∧
    expr (product (t:=t) w xs) ∧ (product (t:=t) w xs).ops=2*xs.length:=by
  induction xs with
  | nil=>simp [product,Expr.evalMap,Wire.evalMap,expr,wire,Expr.ops]
  | cons v xs ih=>
    have a:=wt_ w v false old;have b:=wt_ w v true old
    refine ⟨?_,⟨⟨a.2.1,b.2.1⟩,ih.2.1⟩,?_⟩
    · simp only [product,Expr.evalMap,Op.eval,List.map_cons,List.prod_cons,a.1,b.1,ih.1]
    · simp only [product,Expr.ops,a.2.2,b.2.2,ih.2.2,List.length_cons];omega

theorem extended (j:Fin t)(S T:Finset V)(old:Fin t→QPoly J):
    (extend w j S T).evalMap C (Sum.elim X old)=pad w (old j) S T ∧ expr (extend w j S T) ∧
    (extend w j S T).ops=2*(T\S).card+1:=by
  have p:=product_ w (T\S).toList old
  simp [extend,Expr.evalMap,Op.eval,p.1,reg,Wire.evalMap,pad,free,prod_map_toList,expr,wire,p.2.1,Expr.ops,p.2.2]

variable {g:ℕ}(D:DAG V g)
theorem law (i:Fin g):
    (gateExpr w D i).evalMap C (Sum.elim X (fun j=>compute w D (down i j)))=compute w D i:=by
  conv_rhs=>rw [compute.eq_1]
  unfold gateExpr;cases h:D.node i with
  | lit v b=>exact (wt_ w v b _).1
  | const b=>cases b <;> simp [Expr.evalMap,Wire.evalMap]
  | branch op f=>
    cases op
    · exact congrArg₂ (·+·) (extended w _ _ _ _).1 (extended w _ _ _ _).1
    · rfl

variable [Fintype V]
theorem safe_cost (i:Fin g):expr (gateExpr w D i) ∧ (gateExpr w D i).ops≤4*Fintype.card V+3:=by
  let old:Fin i.val→QPoly J:=fun _=>0
  unfold gateExpr;cases h:D.node i with
  | lit v b=>have a:=wt_ w v b old;exact ⟨a.2.1,by rw [a.2.2];omega⟩
  | const b=>cases b <;> simp [expr,wire,Expr.ops]
  | branch op c=>
    cases op
    · have a:=extended w (c false) (D.scope (down i (c false))) (D.scope i) old
      have b:=extended w (c true) (D.scope (down i (c true))) (D.scope i) old
      refine ⟨⟨a.2.1,b.2.1⟩,?_⟩
      simp only [Expr.ops,a.2.2,b.2.2]
      have l:=card_le_univ (D.scope i\D.scope (down i (c false)))
      have r:=card_le_univ (D.scope i\D.scope (down i (c true)));omega
    · exact ⟨⟨True.intro,True.intro⟩,by simp [reg,Expr.ops]⟩

#print axioms product_
#print axioms law
#print axioms safe_cost
end
end Paper7.PermissionDNNFSyntax
