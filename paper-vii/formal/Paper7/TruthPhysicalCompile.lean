import Paper7.TruthToNand
import Paper7.FinitePrecisionIndexedNand

/-! Actual truth-table to NAND conversion, with a materialized old-port
array after every source gate. The macro has at most 49 instructions;
charged accesses include sequential array and local-scope walks. -/
namespace Paper7.TruthPhysical
open SharedCircuit NandInlining

structure Inline (I:Type) (n m:ℕ) where
  code : Expanded I n m
  visits : ℕ
  queries : ℕ

def inline {I J:Type} {n:ℕ} (p:Program (BoolGate I) n) (s:J→I⊕Fin n) :
    {m:ℕ}→Program (BoolGate J) m→Inline I n m
  | _,.empty=>⟨⟨n,p,id,Fin.elim0⟩,0,0⟩
  | _,.push q g=>
    let t:=inline p s q
    match g with
    | .input j=>match s j with
      | .inl i=>⟨NandInlining.insert t.code (.input i),t.visits+1,t.queries+1⟩
      | .inr i=>⟨retain t.code i,t.visits+1,t.queries+1⟩
    | .constant b=>⟨NandInlining.insert t.code (.constant b),t.visits+1,t.queries⟩
    | .nand i j=>⟨NandInlining.insert t.code (.nand (t.code.fresh i) (t.code.fresh j)),t.visits+1,t.queries+2⟩

theorem inline_spec {I J:Type} {n m:ℕ} (p:Program (BoolGate I) n) (s:J→I⊕Fin n)
    (q:Program (BoolGate J) m) :
    (inline p s q).code=expand p s q ∧ (inline p s q).visits=m ∧ (inline p s q).queries≤2*m := by
  induction q with
  | empty=>exact ⟨rfl,rfl,le_rfl⟩
  | @push m q g ih=>
    cases g with
    | input j=>
      cases h:s j with
      | inl i=>
        simp only [inline,expand,h]
        exact ⟨by rw [ih.1],by omega,by omega⟩
      | inr i=>
        simp only [inline,expand,h]
        exact ⟨by rw [ih.1],by omega,by omega⟩
    | constant b=>
      change NandInlining.insert (inline p s q).code (.constant b)=NandInlining.insert (expand p s q) (.constant b) ∧
        (inline p s q).visits+1=m+1 ∧ (inline p s q).queries≤2*(m+1)
      exact ⟨by rw [ih.1],by omega,by omega⟩
    | nand i j=>
      change NandInlining.insert (inline p s q).code (.nand ((inline p s q).code.fresh i) ((inline p s q).code.fresh j))=
        NandInlining.insert (expand p s q) (.nand ((expand p s q).fresh i) ((expand p s q).fresh j)) ∧
        (inline p s q).visits+1=m+1 ∧ (inline p s q).queries+2≤2*(m+1)
      exact ⟨by rw [ih.1],by omega,by omega⟩

def freeze {I:Type} {n:ℕ} (p:TruthToNand.Compiled I n) : TruthToNand.Compiled I n :=
  let ports:=Vector.ofFn p.refs
  {p with refs:=fun i=>ports[i.val]}

theorem frozen {I:Type} {n:ℕ} (p:TruthToNand.Compiled I n) : freeze p=p := by
  cases p;simp [freeze]

structure Compiled (I:Type) (n:ℕ) where
  code : TruthToNand.Compiled I n
  visits : ℕ
  accesses : ℕ

def build {I:Type} : {n:ℕ}→Program (TruthCNF.Gate I) n→Compiled I n
  | _,.empty=>⟨⟨0,.empty,Fin.elim0⟩,0,0⟩
  | n+1,.push p g=>
    let t:=build p
    let q:=IndexedNand.build (TruthToNand.expression g) .empty
    let a:=inline t.code.body (Sum.map id t.code.refs) q.body
    let c:TruthToNand.Compiled I (n+1):=⟨a.code.length,a.code.body,
      Fin.cases (a.code.fresh q.output) (fun i=>a.code.old (t.code.refs i))⟩
    ⟨freeze c,t.visits+q.visits+a.visits+1,
      t.accesses+(a.queries+n+1)*(n+q.length+1)⟩

theorem build_spec {I:Type} {n:ℕ} (p:Program (TruthCNF.Gate I) n) : (build p).code=TruthToNand.compile p := by
  induction p with
  | empty=>rfl
  | @push n p g ih=>
    let q:=IndexedNand.build (TruthToNand.expression g) (.empty:Program (BoolGate (I⊕Fin n)) 0)
    let a:=inline (build p).code.body (Sum.map id (build p).code.refs) q.body
    change freeze (⟨a.code.length,a.code.body,
      Fin.cases (a.code.fresh q.output) (fun i=>a.code.old ((build p).code.refs i))⟩:TruthToNand.Compiled I (n+1))=_
    rw [frozen]
    have same:a.code=NandInlining.expand (build p).code.body (Sum.map id (build p).code.refs) q.body:=(inline_spec _ _ _).1
    rw [same,ih]
    let make (q:BooleanExpressions.Built (I⊕Fin n) 0):TruthToNand.Compiled I (n+1):=
      let a:=NandInlining.expand (TruthToNand.compile p).body (Sum.map id (TruthToNand.compile p).refs) q.body
      ⟨a.length,a.body,Fin.cases (a.fresh q.output) (fun i=>a.old ((TruthToNand.compile p).refs i))⟩
    change make (IndexedNand.native (IndexedNand.build (TruthToNand.expression g) .empty))=make _
    rw [IndexedNand.certified]

theorem build_work {I:Type} {n:ℕ} (p:Program (TruthCNF.Gate I) n) :
    (build p).visits≤100*n ∧ (build p).accesses≤5000*(n+1)^3 := by
  induction p with
  | empty=>simp [build]
  | @push n p g ih=>
    let q:=IndexedNand.build (TruthToNand.expression g) (.empty:Program (BoolGate (I⊕Fin n)) 0)
    have small: q.length≤49:=by
      have h:=IndexedNand.work (TruthToNand.expression g) (.empty:Program (BoolGate (I⊕Fin n)) 0)
      have eq:=q.size_eq
      have cost:=TruthToNand.expression_cost g
      change q.span=_ ∧ q.visits≤_ at h
      omega
    have visit:q.visits≤49:=
      (IndexedNand.work (TruthToNand.expression g) (.empty:Program (BoolGate (I⊕Fin n)) 0)).2.trans (TruthToNand.expression_cost g)
    have a:=inline_spec (build p).code.body (Sum.map id (build p).code.refs) q.body
    change (build p).visits+q.visits+(inline (build p).code.body (Sum.map id (build p).code.refs) q.body).visits+1≤100*(n+1) ∧
      (build p).accesses+((inline (build p).code.body (Sum.map id (build p).code.refs) q.body).queries+n+1)*(n+q.length+1)≤5000*(n+1+1)^3
    constructor
    · omega
    · have step:((inline (build p).code.body (Sum.map id (build p).code.refs) q.body).queries+n+1)*(n+q.length+1)≤(n+99)*(n+50):=
        Nat.mul_le_mul (by omega) (by omega)
      nlinarith [Nat.zero_le (n^2),Nat.zero_le (n^3)]
end Paper7.TruthPhysical
#print axioms Paper7.TruthPhysical.build_spec
#print axioms Paper7.TruthPhysical.build_work
