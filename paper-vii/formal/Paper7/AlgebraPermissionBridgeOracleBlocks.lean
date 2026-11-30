import Paper7.AlgebraPermissionBridgeOracleTerminal
import Paper7.AlgebraPermissionBridgeBlocks

/-! Hidden arbitrary blocks in an actual cyclically connected directed graph.
The graph-only program chooses its own bounded query. The markers and
cyclic labels enter solely in the completeness proof. -/
namespace Paper7.PermissionBridgeOracleBlocks
open Finset PermissionBridgeReach PermissionBridgeCycles PermissionBridgeLayout PermissionBridgeBlocks
  PermissionBridgeMarked PermissionBridgeQuery PermissionBridgeOracleTerminal

variable {V:Type} [Fintype V] [LinearOrder V] {n:ℕ} (G:Graph V) (root:V)
  (group:V→Fin (n+2)) (start ends:Fin (n+2)→V)
  (atStart:∀i,group (start i)=i) (atEnd:∀i,group (ends i)=i)
  (links:∀x y,G x y=true→group x=group y ∨
    (x=ends (group x) ∧ y=start (group y) ∧ group y=finRotate (n+2) (group x)))
  (connect:G (ends (Fin.last (n+1))) (start 0)=true)

include atStart atEnd links connect in
theorem terminal (bad:Finset V) (limit:ℕ)(room:bad.card≤limit)
    (blocks:∀j,Small (label group) j ∨ Nonempty (Layer G (label group) j) ∨ (∀x,label group x=j→x∈bad)) :
    ∃P,prepare G root limit=some P ∧ arity P≤limit ∧ answer P value=Nat.card (Cycles G):=by
  let marked:V→Bool:=fun x=>decide (x∈bad)
  let u:=ends (Fin.last (n+1));let v:=start 0
  have structure_:Partial (delete G u v) (label group) marked:=by
    refine ⟨threshold G group start ends links,?_⟩
    intro j;rcases blocks j with tiny|extra|unknown
    · exact Or.inl tiny
    · obtain ⟨P⟩:=extra
      exact Or.inr (Or.inl ⟨layer G group start ends atStart atEnd j P⟩)
    · exact Or.inr (Or.inr (fun x hx=>decide_eq_true (unknown x hx)))
  have count:mass marked=bad.card:=by
    let e:{x:V//marked x=true}≃bad:=
      {toFun:=fun x=>⟨x.val,of_decide_eq_true x.property⟩,
       invFun:=fun x=>⟨x.val,decide_eq_true x.property⟩,
       left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
    exact (Fintype.card_congr e).trans (Fintype.card_coe bad)
  apply coverage G root limit u v connect (label group) marked structure_ _ (count.le.trans room)
  refine ⟨start (Fin.last (n+1)),?_⟩
  simp [label,v,atStart]

include atStart atEnd links connect in
theorem planted {X:Type} [Fintype X] (f:X↪V) (limit:ℕ) (room:Fintype.card X≤limit)
    (blocks:∀j,Small (label group) j ∨ Nonempty (Layer G (label group) j) ∨ (∀x,label group x=j→∃i,f i=x)):
    ∃P,prepare G root limit=some P ∧ arity P≤limit ∧ answer P value=Nat.card (Cycles G):=by
  apply terminal G root group start ends atStart atEnd links connect (univ.map f) limit (by simpa using room)
  intro j
  exact (blocks j).imp_right (fun v=>v.imp_right (fun h x hx=>by obtain ⟨i,rfl⟩:=h x hx;exact mem_map.mpr ⟨i,mem_univ _,rfl⟩))

#print axioms terminal
#print axioms planted
end Paper7.PermissionBridgeOracleBlocks
