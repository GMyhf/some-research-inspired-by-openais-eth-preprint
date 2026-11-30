import Paper7.BooleanPortCircuit
import Paper7.TruthPins

/-! An explicit low-degree arithmetic witness for independent literal
weights. Boolean auxiliary variables are summed only after the actual
clause circuit has been constructed and priced. -/

namespace Paper7.CNFArithmeticWitness

open TreeDescent HomogeneousCompilation FiniteArithmetic DefinitionalCNF MvPolynomial
open scoped BigOperators Classical

variable {I V R S : Type} [Fintype I] [CommRing R] [CommRing S]

abbrev Input (I V : Type) := (I×Bool) ⊕ V

def notE {A : Type} (e : Expr R A) : Expr R A :=
  .binary .add (.atom (.inr 1)) (.binary .mul (.atom (.inr (-1))) e)

def listProd {A : Type} : List (Expr R A) → Expr R A
  | [] => .atom (.inr 1)
  | e::es => .binary .mul e (listProd es)

theorem notE_value {A : Type} (f : R →+* S) (e : Expr R A) (x : A → S) :
    (notE e).evalMap f x=1-e.evalMap f x := by
  simp [notE,Expr.evalMap,Wire.evalMap,Op.eval,sub_eq_add_neg]

theorem listProd_value {A : Type} (f : R →+* S) (es : List (Expr R A)) (x : A → S) :
    (listProd es).evalMap f x=(es.map (fun e => e.evalMap f x)).prod := by
  induction es with
  | nil => simp [listProd,Expr.evalMap,Wire.evalMap]
  | cons e es ih => simp [listProd,Expr.evalMap,Op.eval,ih]

theorem listProd_cost {A : Type} (es : List (Expr R A)) :
    (listProd es).ops=(es.map Expr.ops).sum+es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [listProd,Expr.ops,ih,List.map_cons,List.sum_cons,List.length_cons]; omega

def falseLiteral (l : V×Bool) : Expr R (Input I V) :=
  if l.2 then notE (.atom (.inl (.inr l.1))) else .atom (.inl (.inr l.1))

def clause (c : Clause V) : Expr R (Input I V) := notE (listProd (c.map falseLiteral))

def formula (F : CNF V) : Expr R (Input I V) := listProd (F.map clause)

def choice (mark : I → V) (i : I) : Expr R (Input I V) :=
  .binary .add
    (.binary .mul (notE (.atom (.inl (.inr (mark i))))) (.atom (.inl (.inl (i,false)))))
    (.binary .mul (.atom (.inl (.inr (mark i)))) (.atom (.inl (.inl (i,true)))))

noncomputable def witness (F : CNF V) (mark : I → V) : Expr R (Input I V) :=
  .binary .mul (formula F) (finiteProd (choice mark))

def assignment (U : I → Bool → S) (x : V → Bool) : Input I V → S :=
  Sum.elim (fun z => U z.1 z.2) (fun v => BooleanSection.bitValue (x v))

omit [Fintype I] in
theorem false_value (f : R →+* S) (l : V×Bool) (U : I → Bool → S) (x : V → Bool) :
    (falseLiteral (R:=R) l).evalMap f (assignment U x)=
      if literalValue x l then 0 else 1 := by
  rcases l with ⟨v,b⟩
  cases b <;> cases hx : x v <;>
    simp [falseLiteral,notE_value,Expr.evalMap,Wire.evalMap,assignment,literalValue,BooleanSection.bitValue,hx]

omit [Fintype I] in
theorem clause_value (f : R →+* S) (c : Clause V) (U : I → Bool → S) (x : V → Bool) :
    (clause (R:=R) c).evalMap f (assignment U x)=if clauseValue x c then 1 else 0 := by
  rw [clause,notE_value,listProd_value,List.map_map]
  change 1-(c.map (fun l => (falseLiteral (R:=R) l).evalMap f (assignment U x))).prod=_
  have hh : (c.map (fun l => (falseLiteral (R:=R) l).evalMap f (assignment U x))).prod=
      if clauseValue x c then 0 else 1 := by
    induction c with
    | nil => simp [clauseValue]
    | cons l ls ih =>
      rw [List.map_cons,List.prod_cons,false_value,ih]
      change (if literalValue x l then (0:S) else 1)*(if clauseValue x ls then 0 else 1)=
        if literalValue x l || clauseValue x ls then 0 else 1
      cases literalValue x l <;> cases clauseValue x ls <;> simp
  rw [hh]
  cases clauseValue x c <;> simp

omit [Fintype I] in
theorem formula_value (f : R →+* S) (F : CNF V) (U : I → Bool → S) (x : V → Bool) :
    (formula (R:=R) F).evalMap f (assignment U x)=if Holds F x then 1 else 0 := by
  rw [formula,listProd_value,List.map_map]
  induction F with
  | nil => simp [Holds]
  | cons c F ih =>
    simp only [List.map_cons,List.prod_cons,Function.comp_apply,clause_value]
    rw [ih]
    have hc : Holds (c::F) x ↔ clauseValue x c=true ∧ Holds F x := by simp [Holds]
    by_cases h : clauseValue x c=true <;> by_cases hF : Holds F x <;> simp [hc,h,hF]

omit [Fintype I] in
theorem choice_value (f : R →+* S) (mark : I → V) (i : I) (U : I → Bool → S) (x : V → Bool) :
    (choice (R:=R) mark i).evalMap f (assignment U x)=U i (x (mark i)) := by
  simp only [choice,Expr.evalMap,Op.eval,Wire.evalMap,assignment,Sum.elim_inl,Sum.elim_inr,
    notE,BooleanSection.bitValue,map_one,map_neg]
  cases x (mark i) <;> simp

theorem witness_value (f : R →+* S) (F : CNF V) (mark : I → V) (U : I → Bool → S) (x : V → Bool) :
    (witness (R:=R) F mark).compile.evalMap f (assignment U x) ()=
      if Holds F x then ∏ i,U i (x (mark i)) else 0 := by
  rw [expr_compile]
  simp only [witness,Expr.evalMap,Op.eval,formula_value,MainScalar.finiteProd_map,choice_value]
  split_ifs <;> simp

def literals (F : CNF V) : ℕ := (F.map List.length).sum

omit [Fintype I] in
theorem clause_cost (c : Clause V) : (clause (I:=I) (R:=R) c).ops≤3*c.length+2 := by
  have hh : ((c.map (falseLiteral (I:=I) (R:=R))).map Expr.ops).sum≤2*c.length := by
    induction c with
    | nil => simp
    | cons l ls ih =>
      have hl : (falseLiteral (I:=I) (R:=R) l).ops≤2 := by cases h : l.2 <;> simp [falseLiteral,h,notE,Expr.ops]
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  simp only [clause,notE,Expr.ops,listProd_cost,List.length_map]
  omega

omit [Fintype I] in
theorem formula_cost (F : CNF V) : (formula (I:=I) (R:=R) F).ops≤3*literals F+3*F.length := by
  have hh : ((F.map (clause (I:=I) (R:=R))).map Expr.ops).sum≤3*literals F+2*F.length := by
    induction F with
    | nil => simp [literals]
    | cons c F ih =>
      have hc := clause_cost (I:=I) (R:=R) c
      simp only [List.map_cons,List.sum_cons,literals,List.length_cons] at ih ⊢
      omega
  simp only [formula,listProd_cost,List.length_map]
  omega

theorem cost (F : CNF V) (mark : I → V) :
    (witness (R:=R) F mark).compile.gates≤3*literals F+3*F.length+6*Fintype.card I+1 := by
  have hh := formula_cost (I:=I) (R:=R) F
  simp only [Expr.compile_ops,witness,Expr.ops,finiteProd_ops,choice,notE]
  simp only [Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul]
  omega

#print axioms witness_value
#print axioms cost

end Paper7.CNFArithmeticWitness
