import Paper7.AlgebraBridgeOrdinaryCoreNode
import Paper7.AlgebraPermissionBridgeMarked

/-! A request is charged only to actual marked vertices. Marks and
block positions occur solely in this proof; they never occur in a
graph file, frame, or oracle request. Compact child numbering preserves
their exact mass. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary.CorePlan
open PermissionBridgeQuery (Plan arity)
open PermissionBridgeMarked (Partial mass)

def Budget (p:Endpoint) (q:Plan):Prop:=∀(level:Fin p.query.graph.n→ℕ)
  (bad:Fin p.query.graph.n→Bool),Partial p.query.graph.edge level bad→arity q≤mass bad

theorem unknown_source (p:Endpoint) (h:p.inspect=.finish none):
    p.leafValue=none ∧ PermissionBridgeFind.find p.query.graph.edge=none:=by
  apply p.inspect_cases (fun a=>a=.finish none→_) ?_ ?_ ?_ h
  · intro _ _ eq;cases eq
  · intro leaf absent _;exact ⟨leaf,absent⟩
  · intro q _ _ eq
    unfold Found.branch at eq
    split at eq
    · cases eq
    · split at eq <;>cases eq

theorem finish_budget (p:Endpoint) (v:Option ℕ) (h:p.inspect=.finish v):Budget p (finish p v):=by
  intro level bad law
  cases v with
  | none=>
    obtain ⟨leaf,absent⟩:=unknown_source p h
    have all:=PermissionBridgeMarked.unknown p.query.graph.edge level bad law
      p.query.first p.query.second leaf absent
    have counted:=PermissionBridgeMarked.full bad all
    rw [counted,Fintype.card_fin]
    exact le_rfl
  | some k=>exact Nat.zero_le _

theorem numbered_mass {n:ℕ} (S:Finset (Fin n)) (bad:Fin n→Bool):
    mass (fun i:Fin S.card=>bad (Subset.number S i))=mass (fun x:S=>bad x.val):=by
  let e:Fin S.card≃S:=(S.orderIsoOfFin rfl).toEquiv
  exact Fintype.card_congr (e.subtypeEquiv (fun _=>Iff.rfl))

theorem complement_mass {n:ℕ} (S:Finset (Fin n)) (bad:Fin n→Bool):
    mass (fun x:(Sᶜ:Finset (Fin n))=>bad x.val)=mass (fun x:{x:Fin n//x∉S}=>bad x.val):=by
  let e:(Sᶜ:Finset (Fin n))≃{x:Fin n//x∉S}:=Equiv.subtypeEquivRight (fun _=>Finset.mem_compl)
  exact Fintype.card_congr (e.subtypeEquiv (fun _=>Iff.rfl))

theorem splitting_mass (p:Splitting) (bad:Fin p.endpoint.query.graph.n→Bool):
    mass (fun i=>bad (Subset.number p.leftSelection.mask.members i))+
      mass (fun i=>bad (Subset.number p.rightSelection.mask.members i))=mass bad:=by
  rw [numbered_mass,numbered_mass,p.left_members,p.right_members,complement_mass]
  exact PermissionBridgeMarked.split_mass bad p.toFound.cut.S

theorem fork_budget (p l r:Endpoint) (h:p.inspect=.fork l r) (x y:Plan)
    (left:Budget l x) (right:Budget r y):Budget p (PermissionBridgeQuery.merge x y):=by
  obtain ⟨q,hp,hl,hr,_,_⟩:=p.fork_source l r h
  subst p l r
  intro level bad law
  let le:Fin q.left.child.query.graph.n↪Fin q.endpoint.query.graph.n:=
    (Subset.number q.leftSelection.mask.members).toEmbedding
  let re:Fin q.right.child.query.graph.n↪Fin q.endpoint.query.graph.n:=
    (Subset.number q.rightSelection.mask.members).toEmbedding
  have left_:=left (level∘le) (bad∘le)
    (PermissionBridgeMarked.inherit q.endpoint.query.graph.edge level bad law le)
  have right_:=right (level∘re) (bad∘re)
    (PermissionBridgeMarked.inherit q.endpoint.query.graph.edge level bad law re)
  rw [PermissionBridgeQuery.merge_arity]
  exact (Nat.add_le_add left_ right_).trans_eq (splitting_mass q bad)

end Paper7.PermissionBridgeOrdinary.CorePlan
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.finish_budget
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.fork_budget
