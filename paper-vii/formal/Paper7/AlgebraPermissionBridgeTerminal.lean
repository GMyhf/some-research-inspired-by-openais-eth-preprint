import Paper7.AlgebraPermissionBridgeEvaluator
import Paper7.AlgebraPermissionCoreModels

/-! The terminal examines only the original positive permission bundles.
It skips an inconclusive candidate, returns a certified zero on directed
arc deletion disconnecting the shadow, and otherwise tests actual bridges. -/
namespace Paper7.PermissionBridgeTerminal
open Finset CopyCuts PermissionBridgeReach PermissionBridgeFind PermissionBridgeCycles PermissionBridgeBrute PermissionBridgeEvaluator

variable {V:Type} [Fintype V] [LinearOrder V] (G:Graph V) (origin:V)

def candidate (p:V×V):Option ℕ:=
  if G p.1 p.2 then
    let D:=delete G p.1 p.2
    if component (shadow D) origin=univ then
      match find D with
      | none=>none
      | some _=>(run (Fintype.card V) D p.2 p.1).answer
    else some 0
  else none

def evaluate : Option ℕ:=if Fintype.card V≤6 then some (tours G origin).card
  else if component (shadow G) origin=univ then (pairs V).findSome? (candidate G origin) else some 0

theorem candidate_sound (big:3≤Fintype.card V) (p:V×V) (k:ℕ)(ok:candidate G origin p=some k):k=Nat.card (Cycles G):=by
  unfold candidate at ok
  split at ok
  next present=>
    dsimp only at ok;split at ok
    next=>
      split at ok
      next=>contradiction
      next e h=>
        have reduced:=PermissionBridgeEvaluator.sound (Fintype.card V) (delete G p.1 p.2) p.2 p.1 k ok
        exact reduced.trans (Nat.card_congr (cut G big p.1 p.2 e.val.1 e.val.2 present e.property)).symm
    next disconnected=>
      obtain ⟨x,out⟩:=not_forall.mp (fun all=>disconnected (eq_univ_of_forall all))
      letI:=cut_disconnected G p.1 p.2 origin x out
      exact (Option.some.inj ok).symm.trans (by simp)
  next=>contradiction

theorem find_sound {X:Type}(F:X→Option ℕ)(C:ℕ)(h:∀x k,F x=some k→k=C) (l:List X)(k:ℕ)(ok:l.findSome? F=some k):k=C:=by
  induction l with
  | nil=>contradiction
  | cons i l ih=>
    cases eq:F i with
    | none=>exact ih (by simpa [List.findSome?,eq] using ok)
    | some c=>have n:c=k:=by simpa [List.findSome?,eq] using ok
              exact n ▸ h i c eq

theorem sound (k:ℕ)(ok:evaluate G origin=some k):k=Nat.card (Cycles G):=by
  unfold evaluate at ok
  split at ok
  next=>exact (Option.some.inj ok).symm.trans (cycle_count G origin)
  next big=>
    split at ok
    next=>exact find_sound _ _ (candidate_sound G origin (by omega)) _ _ ok
    next broken=>
      obtain ⟨x,out⟩:=not_forall.mp (fun all=>broken (eq_univ_of_forall all))
      letI:=disconnected G origin x out
      exact (Option.some.inj ok).symm.trans (by simp)

variable {N K:ℕ}

def originalGraph (bits:Port N K→Bool) (x y:Fin N):Bool:=
  if ne:x≠y then decide (∀j:Fin K,bits (⟨(x,y),decide_eq_true ne⟩,j)=true) else false

theorem original (large:2≤N)(root:Fin N)(bits:Port N K→Bool)(k:ℕ)(ok:evaluate (originalGraph bits) root=some k):
    k=countCNF root bits:=by
  have graph:=sound _ _ k ok
  refine graph.trans (PermissionCoreModels.count root bits (fun x y=>originalGraph bits x y=true) large ?_).symm
  intro e
  have ne:e.val.1≠e.val.2:=of_decide_eq_true e.property
  simp only [originalGraph,dif_pos ne,decide_eq_true_eq]

#print axioms candidate_sound
#print axioms sound
#print axioms original
end Paper7.PermissionBridgeTerminal
