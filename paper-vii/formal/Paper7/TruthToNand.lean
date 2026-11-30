import Paper7.NandInlining
import Paper7.HamiltonianReachCircuit

namespace Paper7.TruthToNand

open SharedCircuit BooleanExpressions HamiltonianReachCircuit

variable {I : Type} {n : ℕ}

def literal (i : Fin n) (b : Bool) : Expr (I ⊕ Fin n) :=
  if b then .input (.inr i) else .not (.input (.inr i))

def term (op : Bool → Bool → Bool) (i j : Fin n) (a b : Bool) : Expr (I ⊕ Fin n) :=
  .and (.and (literal i a) (literal j b)) (.constant (op a b))

def truth (op : Bool → Bool → Bool) (i j : Fin n) : Expr (I ⊕ Fin n) :=
  anyExpr [term op i j false false,term op i j false true,term op i j true false,term op i j true true]

def expression : TruthCNF.Gate I n → Expr (I ⊕ Fin n)
  | .input i => .input (.inl i)
  | .constant b => .constant b
  | .binary op i j => truth op i j

theorem truth_value (op : Bool → Bool → Bool) (i j : Fin n) (x : I → Bool) (v : Fin n → Bool) :
    (truth op i j).eval (Sum.elim x v)=op (v i) (v j) := by
  cases hi : v i <;> cases hj : v j <;>
    simp [truth,term,literal,anyExpr,Expr.eval,hi,hj]

theorem expression_value (g : TruthCNF.Gate I n) (x : I → Bool) (v : Fin n → Bool) :
    (expression g).eval (Sum.elim x v)=g.value x v := by
  cases g with
  | input => rfl
  | constant => rfl
  | binary op i j => exact truth_value op i j x v

theorem expression_cost (g : TruthCNF.Gate I n) : (expression g).charge≤49 := by
  cases g <;> simp [expression,truth,term,literal,anyExpr,Expr.charge]

structure Compiled (I : Type) (n : ℕ) where
  length : ℕ
  body : Program (BoolGate I) length
  refs : Fin n → Fin length

def compile : {n : ℕ} → Program (TruthCNF.Gate I) n → Compiled I n
  | _, .empty => ⟨0,.empty,Fin.elim0⟩
  | _, .push p g =>
    let t := compile p
    let q := BooleanExpressions.build (expression g) .empty
    let a := NandInlining.expand t.body (Sum.map id t.refs) q.body
    ⟨a.length,a.body,Fin.cases (a.fresh q.output) (fun i => a.old (t.refs i))⟩

theorem cost (p : Program (TruthCNF.Gate I) n) : (compile p).length≤49*n := by
  induction p with
  | empty => simp [compile]
  | @push n p g ih =>
    have he := expression_cost g
    have hl := BooleanExpressions.build_length (expression g) (.empty : Program (BoolGate (I⊕Fin n)) 0)
    have ha := NandInlining.length (compile p).body (Sum.map id (compile p).refs)
      (BooleanExpressions.build (expression g) .empty).body
    change (NandInlining.expand (compile p).body (Sum.map id (compile p).refs)
      (BooleanExpressions.build (expression g) .empty).body).length≤_
    omega

theorem correct (p : Program (TruthCNF.Gate I) n) (x : I → Bool) :
    ∀ i,(compile p).body.run (BoolGate.interpret x) ((compile p).refs i)=
      p.run (TruthCNF.Gate.value x) i := by
  induction p with
  | empty => exact fun i => i.elim0
  | @push n p g ih =>
    let t := compile p
    let q := BooleanExpressions.build (expression g) .empty
    have hh := NandInlining.correct t.body (Sum.map id t.refs) q.body x
    have hx : (fun j : I⊕Fin n => Sum.elim x (t.body.run (BoolGate.interpret x)) (Sum.map id t.refs j))=
        Sum.elim x (p.run (TruthCNF.Gate.value x)) := by
      funext j
      cases j with
      | inl i => rfl
      | inr i => exact ih i
    intro i
    refine Fin.cases ?_ (fun j => (hh.1 _).trans (ih j)) i
    change (NandInlining.expand t.body (Sum.map id t.refs) q.body).body.run (BoolGate.interpret x)
      ((NandInlining.expand t.body (Sum.map id t.refs) q.body).fresh q.output)=_
    rw [hh.2,hx]
    exact (BooleanExpressions.build_correct (expression g) .empty
      (Sum.elim x (p.run (TruthCNF.Gate.value x)))).2.trans (expression_value g x _)

structure Circuit (I : Type) where
  length : ℕ
  body : Program (BoolGate I) length
  output : Fin length

def ofTruth (c : TruthComposition.Circuit I) : Circuit I :=
  ⟨(compile c.body).length,(compile c.body).body,(compile c.body).refs c.output⟩

theorem circuit_correct (c : TruthComposition.Circuit I) (x : I → Bool) :
    (ofTruth c).body.run (BoolGate.interpret x) (ofTruth c).output=c.eval x := correct c.body x c.output

theorem circuit_cost (c : TruthComposition.Circuit I) : (ofTruth c).length≤49*c.length := cost c.body

#print axioms circuit_correct
#print axioms circuit_cost

end Paper7.TruthToNand
