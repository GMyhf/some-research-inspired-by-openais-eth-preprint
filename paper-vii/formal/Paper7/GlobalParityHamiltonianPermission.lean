import Paper7.GlobalParityHamiltonianHard
import Paper7.AlgebraPhysicalPinShape
import Paper7.AlgebraSwitchRing

/-! Populate one designated permission copy of every possible directed
arc in the fixed loopless host. The remaining gates retain their open
signs. Every satisfying assignment contributes precisely one cycle. -/
namespace Paper7.GlobalParityHamiltonianPermission
open GlobalParityHamiltonianGraph GlobalParityHamiltonianSource GlobalParityHamiltonianHard PermanentEncoding
open DefinitionalCNF HCSwitch HamiltonianWitness Equiv
theorem noLoop (T:Table n m h) (a:Vertex n m h):¬T.arc a a:=by
  rcases a with i|⟨p,d⟩
  · change ¬(_ ∧ (i.val=i.val+1 ∨ (i.val=n+m+2 ∧ i.val=0)));omega
  · change ¬((p=p ∧ (d.val+1=d.val ∨ d.val+1=d.val)) ∨ (_ ∧ _ ∧ T.next_ p p) ∨ (_ ∧ _ ∧ _ ∧ p<p))
    unfold Table.next_;omega
theorem closedDiag (T:Table n m h) (i:Fin (N n m h)):host T i i=false:=decide_eq_false (noLoop T _)
def gate {d:ℕ} (G:Fin d→Fin d→Bool) (e:Edge (loopless d)):Bool:=G e.val.1 e.val.2
abbrev OpenCycles {d:ℕ} (G:Fin d→Fin d→Bool):={c:CycleSet (src (loopless d)) (dst (loopless d))//∀e,c.val.val e=true→gate G e=true}
theorem admitted {d:ℕ} (G:Fin d→Fin d→Bool) (c:CycleSet (src (loopless d)) (dst (loopless d))):
    (∀e,c.val.val e=true→gate G e=true) ↔ ∀i,G i (((selections (loopless d)) c).val i)=true:=by
  let D:=loopless d;let f:=((selections D) c).val
  have z (e:Edge D):e.val.2=f e.val.1 ↔ c.val.val e=true:=MatchingPermutation.selected_iff (src D) (dst D) (simple D) c.val.val c.val.property e
  constructor
  · intro condition i;have op:D i (f i)=true:=((selections D) c).property.2 i
    let e:Edge D:=⟨(i,f i),op⟩;exact condition e ((z e).mp rfl)
  · intro condition e sel;have eq:= (z e).mpr sel
    change G e.val.1 e.val.2=true;rw [eq];exact condition _
noncomputable def filtered {d:ℕ} (G:Fin d→Fin d→Bool) (diag:∀i,G i i=false):OpenCycles G≃Supported G:=by
  let D:=loopless d;let S:={f:Supported D//∀i,G i (f.val i)=true}
  let e:OpenCycles G≃S:=Equiv.subtypeEquiv (selections D) (admitted G)
  apply e.trans
  refine ⟨fun q=>⟨q.val.val,q.val.property.1,q.property⟩,fun f=>⟨⟨f.val,f.property.1,?_⟩,f.property.2⟩,fun _=>rfl,fun _=>rfl⟩
  intro i;apply decide_eq_true;intro eq;have edge:=f.property.2 i;rw [←eq,diag] at edge;contradiction
theorem fixed_host (F:CNF (Fin n)) (K:ℕ) (rep:Edge (loopless (N n (padded F).length (PermissionDiagonalOrder.total (padded F))))→Fin K):
    let T:=table (padded F);let G:=host T;let d:=N n (padded F).length (PermissionDiagonalOrder.total (padded F))
    let root:Fin d:=⟨0,by dsimp [d,N];omega⟩
    Nat.card (OrdinaryPermissions.model (HCPermissions.immutable (loopless d) root
      (OrdinaryPermissions.bits (fun _=>true) (fun e i=>if i=rep e then gate G e else true))))=Nat.card {x//Holds F x}:=by
  let T:=table (padded F);let G:=host T;let d:=N n (padded F).length (PermissionDiagonalOrder.total (padded F))
  let r:Fin d:=⟨0,by dsimp [d,N];omega⟩;let D:=loopless d
  have raw:=HCPermissions.full_cube D r rep (gate G)
  change Nat.card (OrdinaryPermissions.model (HCPermissions.immutable D r _))=_
  rw [Nat.card_eq_fintype_card,raw,←Nat.card_eq_fintype_card]
  exact (Nat.card_congr (filtered G (closedDiag T))).trans (Nat.card_congr ((parsimonious F).trans (named T))).symm
#print axioms fixed_host
end Paper7.GlobalParityHamiltonianPermission

