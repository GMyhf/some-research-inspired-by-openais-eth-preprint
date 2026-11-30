import Paper7.AlgebraPermissionBridgeDetection
import Paper7.AlgebraPermissionBridgeTerminal

/-! A single evaluator succeeds on every ordered union of small blocks
and complete internal path blocks, even when it chooses a different
bridge from the supplied structural description. -/
namespace Paper7.PermissionBridgeCoverage
open Finset PermissionBridgeReach PermissionBridgeCycles PermissionBridgeSplit PermissionBridgeFind PermissionBridgeLeaf
  PermissionBridgeEvaluator PermissionBridgeLayout PermissionBridgeTerminal

variable {V:Type} [Fintype V] [LinearOrder V]

theorem path : ∀(n:ℕ){V:Type}[Fintype V][LinearOrder V](G:Graph V)(level:V→ℕ),Shape G level→Fintype.card V≤n→
    ∀a d:V,∃k,(run n G a d).answer=some k:=by
  intro n;induction n with
  | zero=>intro V _ _ G level law size a d;have pos:=Fintype.card_pos_iff.mpr ⟨a⟩;omega
  | succ n ih=>
    intro V _ _ G level law size a d
    rw [run]
    split
    next x h=>exact ⟨x,rfl⟩
    next unknown=>
      obtain ⟨e,yes⟩:=PermissionBridgeDetection.witness G level law a d unknown
      rw [yes]
      let C:=orient G a e.val.1 e.val.2 e.property
      dsimp only
      split
      next=>exact ⟨0,rfl⟩
      next out=>
        split
        next ok=>
          let L:C.S↪V:=Function.Embedding.subtype _
          let R:{x:V//x∉C.S}↪V:=Function.Embedding.subtype _
          obtain ⟨smL,smR⟩:=smaller G a C
          obtain ⟨p,hp⟩:=ih (restricted G) (level ∘ L) (inherit G level law L) (by omega) ⟨a,C.start⟩ C.u
          obtain ⟨q,hq⟩:=ih (restricted G) (level ∘ R) (inherit G level law R) (by omega) C.v ⟨d,out⟩
          refine ⟨p*q,?_⟩
          change (merge (run n (restricted G) (⟨a,C.start⟩:C.S) C.u) (run n (restricted G) C.v (⟨d,out⟩:{x//x∉C.S}))).answer=_
          simp [merge,hp,hq]
        next=>exact ⟨0,rfl⟩

theorem contains {X:Type}(F:X→Option ℕ)(l:List X)(x:X)(k:ℕ)(in_:x∈l)(found:F x=some k):∃c,l.findSome? F=some c:=by
  induction l with
  | nil=>contradiction
  | cons y l ih=>
    cases step:F y with
    | some p=>exact ⟨p,by simp [List.findSome?,step]⟩
    | none=>
      have ne:x≠y:=fun eq=>by subst x;rw [step] at found;contradiction
      obtain ⟨p,good⟩:=ih ((List.mem_cons.mp in_).resolve_left ne)
      exact ⟨p,by simpa [List.findSome?,step] using good⟩

theorem candidate (G:Graph V)(root:V)(u v:V)(arc:G u v=true) (level:V→ℕ) (law:Shape (delete G u v) level)
    (varies:∃b,level b≠level v):∃C,PermissionBridgeTerminal.candidate G root (u,v)=some C:=by
  let D:=delete G u v
  by_cases connected:component (shadow D) root=univ
  · let ⟨b,ne⟩:=varies
    have live:∃x y,isBridge D x y=true:=by
      rcases lt_or_gt_of_ne ne with h|h
      · exact PermissionBridgeDetection.detects D level law root connected (level b) b v le_rfl h
      · exact PermissionBridgeDetection.detects D level law root connected (level v) v b le_rfl h
    obtain ⟨x,y,cut⟩:=live
    cases h:find D with
    | none=>rw [absent D h x y] at cut;contradiction
    | some e=>
      obtain ⟨k,hk⟩:=path (Fintype.card V) D level law (le_refl _) v u
      refine ⟨k,?_⟩;simp only [PermissionBridgeTerminal.candidate,arc,if_true];change (if _ then _ else _)=_;rw [if_pos connected,h];exact hk
  · refine ⟨0,?_⟩;simp only [PermissionBridgeTerminal.candidate,arc,if_true];exact if_neg connected

theorem terminal (G:Graph V)(root:V)(u v:V)(arc:G u v=true) (level:V→ℕ) (law:Shape (delete G u v) level)
    (varies:∃b,level b≠level v):evaluate G root=some (Nat.card (Cycles G)):=by
  obtain ⟨c,found⟩:=candidate G root u v arc level law varies
  have accepted:∃k,evaluate G root=some k:=by
    unfold evaluate;split
    next=>exact ⟨_,rfl⟩
    next=>split
          next=>exact contains _ _ _ _ (mem_pairs (u,v)) found
          next=>exact ⟨_,rfl⟩
  obtain ⟨k,yes⟩:=accepted
  exact yes.trans (congrArg some (PermissionBridgeTerminal.sound G root k yes))

#print axioms path
#print axioms candidate
#print axioms terminal
end Paper7.PermissionBridgeCoverage
