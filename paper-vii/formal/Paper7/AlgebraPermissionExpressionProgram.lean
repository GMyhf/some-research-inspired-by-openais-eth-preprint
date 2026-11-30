import Paper7.AlgebraPermissionPositiveCircuit

/-! Append a binary arithmetic expression to genuinely shared prior
registers. Old register atoms are aliases and cost no new instruction. -/
namespace Paper7.PermissionExpressionProgram
open TreeDescent SharedCircuit PermissionSignedDAG PermissionSignedParts PermissionPositiveCircuit MvPolynomial
noncomputable section
variable {I J K:Type}[Field K][LinearOrder K][IsStrictOrderedRing K]
structure Built (I K:Type)(n:ℕ) where
  len:ℕ
  body:Program (ArithGate I K) len
  old:Fin n→Fin len
  root:Fin len
def carry {n m:ℕ}(f:Fin n→Fin m):I⊕Fin n→I⊕Fin m:=Sum.map id f
def applyOp {n:ℕ}(op:Op)(a b:Fin n):ArithGate I K n:=match op with | .add=>.add a b | .mul=>.mul a b
def build (e:Expr K J){n:ℕ}(p:Program (ArithGate I K) n)(ref:J→I⊕Fin n):Built I K n:=
  match e with
  | .atom (.inl j)=>match ref j with
    | .inl i=>⟨n+1,p.push (.input i),Fin.succ,0⟩
    | .inr r=>⟨n,p,id,r⟩
  | .atom (.inr c)=>⟨n+1,p.push (.constant c),Fin.succ,0⟩
  | .binary op a b=>
    let l:=build a p ref
    let r:=build b l.body (carry l.old ∘ ref)
    ⟨r.len+1,r.body.push (applyOp op (r.old l.root) r.root),fun i=>(r.old (l.old i)).succ,0⟩

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
theorem price (e:Expr K J){n:ℕ}(p:Program (ArithGate I K) n)(ref:J→I⊕Fin n):
    (build e p ref).len≤n+2*e.ops+1:=by
  induction e generalizing n with
  | atom w=>cases w with | inr c=>rfl | inl j=>cases eq:ref j <;> simp [build,eq,Expr.ops]
  | binary op a b ia ib=>
    have lt:=ia p ref;have rt:=ib (build a p ref).body (carry (build a p ref).old ∘ ref)
    change (build b (build a p ref).body (carry (build a p ref).old ∘ ref)).len+1≤n+2*(a.ops+b.ops+1)+1
    omega

abbrev vals {n:ℕ}(p:Program (ArithGate I K) n):Fin n→P I K:=p.formal.values X
def inputs {n:ℕ}(p:Program (ArithGate I K) n)(ref:J→I⊕Fin n)(j:J):P I K:=(ref j).elim X (vals p)
omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem values (e:Expr K J){n:ℕ}(p:Program (ArithGate I K) n)(ref:J→I⊕Fin n):
    let r:=build e p ref
    (∀i,vals r.body (r.old i)=vals p i) ∧ vals r.body r.root=e.evalMap C (inputs p ref):=by
  induction e generalizing n with
  | atom w=>cases w with
    | inr c=>exact ⟨fun _=>rfl,rfl⟩
    | inl j=>
      dsimp only [build,Expr.evalMap,Wire.evalMap,inputs,Sum.elim_inl]
      cases ref j <;> exact ⟨fun _=>rfl,rfl⟩
  | binary op a b ia ib=>
    let l:=build a p ref
    let r:=build b l.body (carry l.old ∘ ref)
    obtain ⟨la,lv⟩:=ia p ref
    obtain ⟨ra,rv⟩:=ib l.body (carry l.old ∘ ref)
    have same:inputs l.body (carry l.old ∘ ref)=inputs p ref:=by
      funext j;unfold inputs;simp only [Function.comp_apply,carry];cases ref j with
      | inl i=>rfl
      | inr t=>exact la t
    refine ⟨fun i=>(ra (l.old i)).trans (la i),?_⟩
    change vals (r.body.push (applyOp op (r.old l.root) r.root)) 0=op.eval _ _
    have head:vals (r.body.push (applyOp op (r.old l.root) r.root)) 0=op.eval (vals r.body (r.old l.root)) (vals r.body r.root):=by cases op <;> rfl
    rw [head,ra,lv,rv,same]

omit [IsStrictOrderedRing K] in
theorem positive_ (e:Expr K J)(ok:expr e){n:ℕ}(p:Program (ArithGate I K) n)(safe:positive p)(ref:J→I⊕Fin n):
    positive (build e p ref).body:=by
  induction e generalizing n with
  | atom w=>cases w with
    | inr c=>exact ⟨safe,ok⟩
    | inl j=>dsimp only [build];cases ref j;exact ⟨safe,True.intro⟩;exact safe
  | binary op a b ia ib=>
    refine ⟨ib ok.2 _ (ia ok.1 p safe ref) _,?_⟩;cases op <;> trivial

#print axioms price
#print axioms values
#print axioms positive_
end
end Paper7.PermissionExpressionProgram
