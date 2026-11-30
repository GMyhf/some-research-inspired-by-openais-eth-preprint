import Paper7.AlgebraPermissionDNNFSyntax

/-! Compile the original indexed DNNF once in its topological order.
Its children are true saved registers; smoothing duplicates no sub-DAG. -/
namespace Paper7.PermissionDNNFProgram
open Finset TreeDescent SharedCircuit DNNF MvPolynomial PermissionWeightedScope PermissionScopeSmoothing
open PermissionExpressionProgram PermissionSignedDAG
open scoped Classical
noncomputable section
variable {V J:Type}[Fintype V][DecidableEq V](w:V→Bool→Option J){g:ℕ}(D:DAG V g)
structure Table (J:Type)(t:ℕ) where
  len:ℕ
  body:Program (ArithGate J ℚ) len
  reg:Fin t→Fin len

def ref {t:ℕ}(b:Table J t):J⊕Fin t→J⊕Fin b.len:=Sum.map id b.reg
def step {t:ℕ}(b:Table J t)(e:Expr ℚ (J⊕Fin t)):Table J (t+1):=
  let r:=build e b.body (ref b)
  ⟨r.len,r.body,Fin.lastCases r.root (fun j=>r.old (b.reg j))⟩
def bank:(t:ℕ)→t≤g→Table J t
  | 0,_=>⟨0,.empty,Fin.elim0⟩
  | t+1,h=>step (bank t (by omega)) (PermissionDNNFSyntax.gateExpr w D ⟨t,h⟩)

theorem checked (t:ℕ)(h:t≤g):
    let b:=bank w D t h
    positive b.body ∧ b.len≤t*(8*Fintype.card V+7) ∧
    ∀j,vals b.body (b.reg j)=compute w D ⟨j.val,lt_of_lt_of_le j.isLt h⟩:=by
  induction t with
  | zero=>exact ⟨True.intro,by simp [bank],fun j=>j.elim0⟩
  | succ t ih=>
    let i:Fin g:=⟨t,h⟩
    let b:=bank w D t (by omega)
    let e:=PermissionDNNFSyntax.gateExpr w D i
    let r:=build e b.body (ref b)
    obtain ⟨pos,sz,available⟩:=ih (show t≤g by omega)
    have syn:=PermissionDNNFSyntax.safe_cost w D i
    have fees:=price e b.body (ref b)
    obtain ⟨keep,new⟩:=values e b.body (ref b)
    have in_:inputs b.body (ref b)=Sum.elim X (fun j=>compute w D (down i j)):=by
      funext z;cases z with | inl v=>rfl | inr j=>exact available j
    change positive r.body ∧ r.len≤(t+1)*(8*Fintype.card V+7) ∧ _
    refine ⟨positive_ e syn.1 b.body pos _,?_,?_⟩
    · change b.len≤t*(8*Fintype.card V+7) at sz
      change r.len≤b.len+2*e.ops+1 at fees
      have gates:e.ops≤4*Fintype.card V+3:=syn.2
      rw [Nat.succ_mul];omega
    · intro j;refine Fin.lastCases ?_ (fun k=>?_) j
      · change vals r.body (Fin.lastCases r.root (fun k=>r.old (b.reg k)) (Fin.last t))=_
        rw [Fin.lastCases_last]
        exact new.trans ((congrArg (fun x=>e.evalMap C x) in_).trans (PermissionDNNFSyntax.law w D i))
      · change vals r.body (Fin.lastCases r.root (fun k=>r.old (b.reg k)) k.castSucc)=_
        rw [Fin.lastCases_castSucc];exact (keep (b.reg k)).trans (available k)

def complete:Built J ℚ (bank w D g le_rfl).len:=
  let b:=bank w D g le_rfl
  build (PermissionDNNFSyntax.extend w D.root (D.scope D.root) univ) b.body (ref b)

theorem synthesis:
    let r:=complete w D
    positive r.body ∧ r.len≤8*(Fintype.card V+1)*(g+1) ∧ vals r.body r.root=output w D:=by
  let b:=bank w D g le_rfl
  let e:=PermissionDNNFSyntax.extend w D.root (D.scope D.root) univ
  obtain ⟨pos,sz,available⟩:=checked w D g le_rfl
  let old:=compute w D
  have syn:=PermissionDNNFSyntax.extended w D.root (D.scope D.root) univ old
  have in_:inputs b.body (ref b)=Sum.elim X old:=by
    funext z;cases z with | inl v=>rfl | inr j=>exact available j
  refine ⟨positive_ e syn.2.1 b.body pos _,?_,?_⟩
  · have fees:=price e b.body (ref b)
    change b.len≤g*(8*Fintype.card V+7) at sz
    have sub:=card_le_univ ((univ:Finset V)\D.scope D.root)
    change (complete w D).len≤b.len+2*e.ops+1 at fees
    have ar:e.ops=2*(univ\D.scope D.root).card+1:=syn.2.2
    nlinarith only [fees,ar,sz,sub]
  · exact (values e b.body (ref b)).2.trans ((congrArg (fun x=>e.evalMap C x) in_).trans syn.1)

#print axioms checked
#print axioms synthesis
end
end Paper7.PermissionDNNFProgram
