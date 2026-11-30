import Paper7.AlgebraPermissionUniversalVerifier
import Paper7.DefinitionalCNF

/-! One ordinary bounded-width CNF for a whole returned child. Each
accepted fixed-length bit witness has exactly one definitional gate
extension. Gate count includes all four p-bit constants at every
physical old occurrence. -/
namespace Paper7.PermissionUniversalVerifierQuery
open DefinitionalCNF CNFCloning FiniteThreshold BooleanExpressions PermissionBridgeGateLeaf
  PermissionUniversalVerifier PermissionUniversalOccurrenceCount SharedCircuit
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] (F:CNF V) (Q:Matrix Bool Bool ℤ) (p k:ℕ)

def repack:{x:Bits F p k→Bool // Valid F Q p k x}≃Witness F Q p k where
  toFun x:=⟨x.val∘extra F p k,⟨x.val∘var F p k,⟨⟨x.val∘occ F p k,x.property.1⟩,fun e=>⟨x.val∘block F p k e,x.property.2 e⟩⟩⟩⟩
  invFun z:=⟨Sum.elim z.2.1 (Sum.elim z.2.2.1.val (Sum.elim (fun i=>(z.2.2.2 i.1).val i.2) z.1)),
    z.2.2.1.property,fun e=>(z.2.2.2 e).property⟩
  left_inv x:=by apply Subtype.ext;funext i;rcases i with i|e|j|q <;> rfl
  right_inv z:=rfl

omit [Fintype V] in
theorem cost {I:Type} (q:I) (u v:Expr I):(choose q u v).charge=u.charge+v.charge+10:=by
  dsimp [choose,Expr.charge];omega

omit [Fintype V] in
theorem edge_cost (e:Position F):(accepted F Q p k e).charge=92*p+34:=by
  simp only [accepted,cost,PermissionUniversalVerifier.compare,lessConstant_charge];omega

omit [Fintype V] in
theorem gates (small:∀C∈F,C.length≤3):
    (check F Q p k).charge≤18*F.length+Fintype.card (Position F)*(92*p+36)+4:=by
  have leaf (c:Fin F.length) (j:Fin F[c].length):(signedLit F p k c j).charge≤2:=by
    unfold signedLit;split <;> simp [Expr.charge]
  have clause (c:Fin F.length):(clauseTest F p k c).charge≤16:=
    (some_bound _ 2 (leaf c)).trans (by have:=small F[c] (List.getElem_mem ..);omega)
  have a:=all_bound _ 16 clause
  have b:=all_bound (fun i:Fin (Fintype.card (Position F))=>accepted F Q p k ((Fintype.equivFin _).symm i)) (92*p+34)
    (fun i=>(edge_cost F Q p k _).le)
  change (every (clauseTest F p k)).charge+(every _).charge+2≤_
  nlinarith only [a,b]

theorem ordinary (small:∀C∈F,C.length≤3):
    ∃s:ℕ,∃P:Program (BoolGate (Bits F p k)) s,∃o:Fin s,
      s≤18*F.length+Fintype.card (Position F)*(92*p+36)+4 ∧
      (withOutput P o).length≤3*s+1 ∧ (∀C∈withOutput P o,C.length≤3) ∧
      ((Nat.card {v:Bits F p k⊕Fin s→Bool // Holds (withOutput P o) v}:ℕ):FinitePrecision.Word p)=
        (((2:ℤ)^k*PermissionUniversalSoft.soft (PermissionUniversalSoft.formula F) Q:ℤ):FinitePrecision.Word p):=by
  classical
  obtain ⟨s,P,o,hs,eval⟩:=expression_circuit (check F Q p k)
  have size:=output_size P o
  refine ⟨s,P,o,hs ▸ gates F Q p k small,size.1,size.2,?_⟩
  rw [parsimonious_count]
  have bij:{x:Bits F p k→Bool // P.run (BoolGate.interpret x) o=true}≃{x:Bits F p k→Bool // Valid F Q p k x}:=
    Equiv.subtypeEquivRight (fun x=>by rw [eval];exact semantics F Q p k x)
  rw [Nat.card_congr (bij.trans (repack F Q p k))]
  exact PermissionUniversalOccurrenceCount.exact F Q p k

#print axioms repack
#print axioms gates
#print axioms ordinary
end Paper7.PermissionUniversalVerifierQuery
