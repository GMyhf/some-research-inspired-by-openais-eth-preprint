import Paper7.AlgebraPermissionBridgeIntervalCore
import Paper7.AlgebraPermissionBridgeCoreClock
import Paper7.AlgebraBridgeOrdinaryCoreTerminal

/-! A single raw graph algorithm accepts a cyclic layout with one arbitrary
interval and disjoint bounded switches. Its one optional ordinary query
has no more vertices than that interval. -/
namespace Paper7.PermissionBridgeOrdinary.CorePlan
open Finset CycleCompletion HamiltonianClock PermissionBridgeReach PermissionBridgeCycles PermissionBridgeIntervals
  PermissionBridgeIntervalCore PermissionBridgeOracleTerminal PermissionBridgeMarked PermissionBridgeQuery
open scoped Classical

def Source.ofGraph {N:ℕ} (G:Graph (Fin N)) (root:Fin N) (limit:ℕ):Source:=
  ⟨⟨⟨N,G⟩,root⟩,limit⟩

variable {N:ℕ} {B:Type} {m:ℕ} (G:Graph (Fin N))(root first:Fin N)(f:Spanning (Fin N))
  (p:B×Fin (m+1)↪Fin N)(spine:∀b (j:Fin m),f.val (p (b,j.castSucc))=p (b,j.succ))
  (noRoot:∀b (j:Fin m),p (b,j.succ)≠first) (bad:Finset (Fin N))
  (off:∀t,p t∉bad) (lo hi:ℕ)(lh:lo≤hi)
  (interval:∀x,x∈bad ↔ lo≤position f.val first f.property x ∧ position f.val first f.property x≤hi)
  (edges:∀x y,G x y=true→(x∈bad ∧ y∈bad) ∨ (∃b i j,x=p (b,i) ∧ y=p (b,j)) ∨ y=f.val x)
  (connector:G (f.val.symm first) first=true)

include spine noRoot off lh interval edges connector in
theorem hidden_ring (width:m+1≤6)(limit:ℕ)(amount:bad.card≤limit)(both:bad.Nonempty ∧ bad≠univ):
    ∃P,(Source.ofGraph G root limit).prepared=some P ∧ arity P≤limit ∧ answer P value=Nat.card (Cycles G):=by
  let before:=f.val.symm first
  let tm:=position f.val first f.property
  have enter:f.val before=first:=f.val.apply_symm_apply first
  have inj:Function.Injective tm:=fun _ _ eq=>(orbit f.val first f.property).symm.injective (Fin.ext eq)
  have slots(b:B)(j:Fin (m+1)):tm (p (b,j))=tm (p (b,0))+j.val:=by
    induction j using Fin.induction with
    | zero=>simp
    | succ i ih=>
      have go:=(position_legal f.val first f.property).2 (p (b,i.castSucc)) (fun eq=>noRoot b i ((spine b i).symm.trans eq))
      change tm (f.val (p (b,i.castSucc)))=tm (p (b,i.castSucc))+1 at go
      rw [spine] at go
      change tm (p (b,i.succ))=tm (p (b,0))+(i.val+1)
      rw [go,ih];change tm (p (b,0))+i.val+1=tm (p (b,0))+(i.val+1);omega
  have steps(x y:Fin N)(arc:delete G before first x y=true):
      (x∈bad ∧ y∈bad) ∨ (∃b i j,x=p (b,i) ∧ y=p (b,j)) ∨ tm y=tm x+1:=by
    simp only [delete,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at arc
    rcases edges x y arc.1 with a|b|eq
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · have out:y≠first:=fun same=>arc.2 ⟨f.val.injective (eq.symm.trans (same.trans enter.symm)),same⟩
      exact Or.inr (Or.inr ((congrArg tm eq).trans ((position_legal f.val first f.property).2 x (eq ▸ out))))
  let L:=level_ p tm lo hi
  let marked(x:Fin N):=decide (x∈bad)
  have law:=structure_ p tm inj slots bad lo hi lh interval off (delete G before first) width steps
  have differing:∃x,L x≠L first:=by
    by_contra! same
    obtain ⟨a,inside⟩:=both.1
    have universal:=eq_univ_of_forall (fun x=>(middle p tm bad lo hi lh interval off x).mp
      ((same x).trans ((same a).symm.trans ((middle p tm bad lo hi lh interval off a).mpr inside))))
    exact both.2 universal
  have e:{x:Fin N//marked x=true}≃bad:=
    {toFun:=fun x=>⟨x.val,of_decide_eq_true x.property⟩,invFun:=fun x=>⟨x.val,decide_eq_true x.property⟩,
     left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
  apply (Source.ofGraph G root limit).prepared_complete before first connector L marked law differing
  exact ((Fintype.card_congr e).trans (Fintype.card_coe bad)).le.trans amount

#print axioms hidden_ring
end Paper7.PermissionBridgeOrdinary.CorePlan
