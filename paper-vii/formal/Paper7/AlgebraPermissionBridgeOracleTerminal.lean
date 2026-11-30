import Paper7.AlgebraPermissionBridgeOracleBudget

/-! Inspect raw graph candidates before any query. The returned plan
contains zero or one ordinary endpoint instance, with an enforced bound
on the total number of its vertices. -/
namespace Paper7.PermissionBridgeOracleTerminal
open Finset PermissionBridgeReach PermissionBridgeCycles PermissionBridgeFind PermissionBridgeMarked PermissionBridgeQuery
  PermissionBridgeBrute PermissionBridgeOraclePlan

variable {V:Type} [Fintype V] [LinearOrder V] (G:Graph V)(root:V)(limit:ℕ)

def candidate(p:V×V):Option Plan:=if G p.1 p.2 then
  let D:=delete G p.1 p.2
  if component (shadow D) root=univ then
    match find D with
    | none=>none
    | some _=>let plan:=run (Fintype.card V) D p.2 p.1
              if arity plan≤limit then some plan else none
  else some (known 0)
  else none

def prepare:Option Plan:=if Fintype.card V≤6 then some (known (tours G root).card)
  else if component (shadow G) root=univ then (pairs V).findSome? (candidate G root limit) else some (known 0)

def perform (oracle:Query→ℕ):Option ℕ:=(prepare G root limit).map (fun plan=>answer plan oracle)

theorem candidate_sound (large:3≤Fintype.card V) (e:V×V)(P:Plan)(accepted:candidate G root limit e=some P):
    arity P≤limit ∧ answer P value=Nat.card (Cycles G):=by
  unfold candidate at accepted;split at accepted
  next on=>dsimp only at accepted;split at accepted
           next=>split at accepted
                 next=>contradiction
                 next bridge _=>split at accepted
                                next bound=>
                                  obtain rfl:=Option.some.inj accepted
                                  exact ⟨bound,(PermissionBridgeOraclePlan.sound _ _ _ _).trans (Nat.card_congr
                                    (cut G large e.1 e.2 bridge.val.1 bridge.val.2 on bridge.property)).symm⟩
                                next=>contradiction
           next broken=>
             obtain rfl:=Option.some.inj accepted
             obtain ⟨x,no⟩:=not_forall.mp (fun all=>broken (eq_univ_of_forall all))
             letI:=cut_disconnected G e.1 e.2 root x no
             exact ⟨Nat.zero_le _,(known_answer _).trans (by simp)⟩
  next=>contradiction

theorem sound (P:Plan)(accepted:prepare G root limit=some P):arity P≤limit ∧ answer P value=Nat.card (Cycles G):=by
  unfold prepare at accepted;split at accepted
  next=>obtain rfl:=Option.some.inj accepted;exact ⟨Nat.zero_le _,(known_answer _).trans (cycle_count G root)⟩
  next large=>split at accepted
              next=>obtain ⟨e,_,eq⟩:=List.exists_of_findSome?_eq_some accepted
                    exact candidate_sound G root limit (by omega) e P eq
              next broken=>
                obtain rfl:=Option.some.inj accepted
                obtain ⟨x,no⟩:=not_forall.mp (fun all=>broken (eq_univ_of_forall all))
                letI:=disconnected G root x no
                exact ⟨Nat.zero_le _,(known_answer _).trans (by simp)⟩

theorem coverage (u v:V)(arc:G u v=true)(level:V→ℕ)(marked:V→Bool) (law:Partial (delete G u v) level marked)
    (varies:∃x,level x≠level v)(budget:mass marked≤limit):
    ∃P,prepare G root limit=some P ∧ arity P≤limit ∧ answer P value=Nat.card (Cycles G):=by
  let D:=delete G u v
  have good:∃p,candidate G root limit (u,v)=some p:=by
    by_cases connected:component (shadow D) root=univ
    · obtain ⟨x,ne⟩:=varies
      have exists_:∃i j,isBridge D i j=true:=by
        rcases lt_or_gt_of_ne ne with h|h
        · exact PermissionBridgeDetection.detects_of_thin D level law.thin root connected (level x) x v le_rfl h
        · exact PermissionBridgeDetection.detects_of_thin D level law.thin root connected (level v) v x le_rfl h
      obtain ⟨i,j,yes⟩:=exists_
      cases h:find D with
      | none=>rw [absent D h i j] at yes;contradiction
      | some e=>
        let p:=run (Fintype.card V) D v u
        have fits:arity p≤limit:=(PermissionBridgeOracleBudget.bound _ D level marked law (le_refl _) v u).trans budget
        refine ⟨p,?_⟩;simp only [candidate,arc,if_true];change (if _ then _ else _)=_;rw [if_pos connected,h];exact if_pos fits
    · refine ⟨known 0,?_⟩;simp only [candidate,arc,if_true];exact if_neg connected
  have found:∃p,prepare G root limit=some p:=by
    unfold prepare;split
    next=>exact ⟨_,rfl⟩
    next=>split
          next=>
            obtain ⟨p,hp⟩:=good
            cases out:(pairs V).findSome? (candidate G root limit) with
            | some plan=>exact ⟨plan,rfl⟩
            | none=>rw [List.findSome?_eq_none_iff.mp out (u,v) (mem_pairs _)] at hp;contradiction
          next=>exact ⟨_,rfl⟩
  obtain ⟨p,yes⟩:=found
  exact ⟨p,yes,sound G root limit p yes⟩

#print axioms sound
#print axioms coverage
end Paper7.PermissionBridgeOracleTerminal
