import Paper7.FinitePrecisionUniversalRows
import Paper7.FinitePrecisionIndexedNand
import Paper7.FinitePrecisionIndexedBundle

/-! Generate the actual two row macros, translate each expression once
to NAND, copy the Boolean opcodes, and splice the two macros into the
shared verifier. Saved row addresses are materialized in an array. -/

namespace Paper7.UniversalGenerator
open SharedCircuit UniversalCodec UniversalExecution TruthComposition BooleanExpressions
variable {I:Type} {s n:ℕ}

structure Macro (I:Type) where
  value : Circuit I
  steps : ℕ

def emit (e:Expr I) : Macro I:=
  let a:=IndexedNand.build e .empty
  let b:=IndexedNand.boolCopy a.body
  ⟨⟨a.length,b.1,a.output⟩,a.visits+a.span+b.2⟩

theorem emit_value (e:Expr I) : (emit e).value=ofExpr e := by
  simp only [emit,IndexedNand.bool_spec]
  let view (b:Built I 0):Circuit I:=⟨b.length,TruthCNF.ofNand b.body,b.output⟩
  exact congrArg view (IndexedNand.certified e .empty)

theorem emit_steps (e:Expr I) : (emit e).steps≤3*(emit e).value.length := by
  have w:=IndexedNand.work e (.empty : Program (BoolGate I) 0)
  have sz:=(IndexedNand.build e (.empty : Program (BoolGate I) 0)).size_eq
  simp only [emit,IndexedNand.bool_spec]
  omega

def freeze (p:State I n) : State I n:=
  let cells:=Vector.ofFn p.values
  {p with values:=fun j=>cells[j.val]}

theorem frozen (p:State I n) : freeze p=p :=by cases p;simp [freeze]

def choose {X:Type} (a b:X) (i:Fin 2) :=if i.val=0 then a else b

def assembled (p:State I n) (q:TruthInlining.Bundle (I⊕Fin p.length) 2)
    (a:Appended I p.length q.length) : State I (n+1):=
  ⟨a.length,a.body,Fin.cases (a.fresh (q.outputs 0)) (fun i=>a.old (p.values i)),a.fresh (q.outputs 1)⟩

structure Patch (I:Type) (n:ℕ) where
  state : State I (n+1)
  steps : ℕ
  span : ℕ

def patch (p:State I n) (a b:Macro (I⊕Fin p.length)) : Patch I n:=
  let t:=IndexedInlining.panel 2 (choose a.value b.value)
  let c:=IndexedInlining.copy p.body id t.value.body
  ⟨freeze (assembled p t.value (IndexedInlining.asApp c)),
    a.steps+b.steps+t.visits+t.links+c.visits+c.links+(n+1),c.visits⟩

theorem patch_state (p:State I n) (a b:Macro (I⊕Fin p.length)) :
    (patch p a b).state=
      let q:=TruthInlining.bundle 2 (choose a.value b.value)
      assembled p q (TruthInlining.expand p.body id q.body) := by
  let t:=IndexedInlining.panel 2 (choose a.value b.value)
  let make (q:TruthInlining.Bundle (I⊕Fin p.length) 2):=assembled p q (TruthInlining.expand p.body id q.body)
  change freeze (assembled p t.value _)=_
  rw [frozen,IndexedInlining.copied]
  exact congrArg make (IndexedInlining.panel_value 2 (choose a.value b.value))

theorem patch_work (p:State I n) (a b:Macro (I⊕Fin p.length))
    (ha:a.steps≤3*a.value.length) (hb:b.steps≤3*b.value.length) :
    (patch p a b).span=a.value.length+b.value.length ∧
    (patch p a b).steps≤9*(a.value.length+b.value.length)+(n+1) := by
  let f:=choose a.value b.value
  let t:=IndexedInlining.panel 2 f
  have fl:(∑i,(f i).length)=a.value.length+b.value.length:=by simp [f,choose,Fin.sum_univ_two]
  have pw:=IndexedInlining.panel_work 2 f
  change t.visits=_ ∧ t.links≤_ at pw
  rw [fl] at pw
  have tlen:t.value.length=a.value.length+b.value.length:=by
    rw [show t.value=TruthInlining.bundle 2 f from IndexedInlining.panel_value 2 f,TruthInlining.bundle_length,fl]
  let c:=IndexedInlining.copy p.body id t.value.body
  have cw:=IndexedInlining.work p.body id t.value.body
  change c.visits=_ ∧ c.links≤_ at cw
  change c.visits=_ ∧ a.steps+b.steps+t.visits+t.links+c.visits+c.links+(n+1)≤_
  omega

def makeStep (p:State I n) (desc:Fin (width s)→I) (data:Fin s→I) (q:Row (UniversalRow.Input s n)) :=
  patch p (emit (q.output.map (wiring p desc data)))
    (emit (.and (.input (.inr p.valid)) (q.valid.map (wiring p desc data))))

theorem make_state (p:State I n) (hn:n≤s) (desc:Fin (width s)→I) (data:Fin s→I) :
    (makeStep p desc data (row s n)).state=advance p desc data := by
  rw [makeStep,row_spec s n hn,patch_state,emit_value,emit_value];rfl

def rowLimit (s n:ℕ):=(2+s+n^2)*(8*width s+15)+5

theorem make_work (p:State I n) (hn:n≤s) (desc:Fin (width s)→I) (data:Fin s→I) :
    (makeStep p desc data (row s n)).steps≤9*rowLimit s n+(n+1) := by
  rw [makeStep,row_spec s n hn]
  dsimp only
  apply (patch_work _ _ _ (emit_steps _) (emit_steps _)).2.trans
  rw [emit_value,emit_value,ofExpr_length,ofExpr_length,Expr.charge_map]
  simp only [Expr.charge,Expr.charge_map]
  have a:=UniversalRow.output_cost s n
  have b:=UniversalRow.valid_cost s n
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  unfold rowLimit
  nlinarith

#print axioms make_state
#print axioms make_work
end Paper7.UniversalGenerator
