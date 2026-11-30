import Paper7.AlgebraPermissionBridgeOracleTerminal
import Paper7.AlgebraPermissionBridgeGateTiny

/-! Numbering an induced subproblem preserves the actual terminal tests,
the two possible directed edge deletions, both endpoint counts, and
the public coordinates of every detected cut. -/
namespace Paper7.PermissionBridgeReindex
open Finset PermissionBridgeReach PermissionBridgeCycles PermissionBridgeLeaf PermissionBridgeLocal PermissionBridgeSplit
  PermissionBridgeBrute PermissionPathRelabel

variable {X Y:Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  (e:X≃Y) (G:Graph X)(H:Graph Y)(eq:∀x y,H (e x) (e y)=G x y)

include eq in
theorem reach (a x:X): e x∈component H (e a) ↔ x∈component G a:=by
  rw [PermissionBridgeReach.exact_,PermissionBridgeReach.exact_]
  constructor
  · intro path
    have h:=path.lift e.symm (fun i j on=>by
      obtain ⟨u,rfl⟩:=e.surjective i;obtain ⟨v,rfl⟩:=e.surjective j
      simpa only [Equiv.symm_apply_apply,eq] using on)
    simpa only [Equiv.symm_apply_apply] using h
  · exact Relation.ReflTransGen.lift e (fun i j on=>(eq i j).trans on)

include eq in
omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem shadow_ (x y:X):shadow H (e x) (e y)=shadow G x y:=by simp only [shadow,eq]

include eq in
omit [Fintype X] [Fintype Y] in
theorem deleted (u v x y:X):delete H (e u) (e v) (e x) (e y)=delete G u v x y:=by simp only [delete,eq,Equiv.apply_eq_iff_eq]

include eq in
omit [Fintype X] [Fintype Y] in
theorem removed (u v x y:X):removePair H (e u) (e v) (e x) (e y)=removePair G u v x y:=by simp only [removePair,eq,Equiv.apply_eq_iff_eq]

include eq in
theorem connected (a:X):component H (e a)=univ ↔ component G a=univ:=by
  constructor
  · intro full;apply eq_univ_of_forall;intro x
    exact (reach e G H eq a x).mp (full ▸ mem_univ _)
  · intro full;apply eq_univ_of_forall;intro y
    obtain ⟨x,rfl⟩:=e.surjective y
    exact (reach e G H eq a x).mpr (full ▸ mem_univ _)

include eq in
theorem side_ (j k x:X):e x∈side H (e j) (e k) ↔ x∈side G j k:=
  reach e _ _ (removed e _ _ (shadow_ e G H eq) j k) j x

include eq in
theorem bridge (j k:X):isBridge H (e j) (e k)=isBridge G j k:=by
  simp only [isBridge,shadow_ e G H eq,side_ e G H eq]

include eq in
theorem degree (a d:X):passes H (e a) (e d)=passes G a d:=by
  apply Bool.eq_iff_iff.mpr
  simp only [passes,decide_eq_true_eq,connected e _ _ (shadow_ e G H eq)]
  have inbound: (∀y,y≠e a→∃v,H v y=true) ↔ (∀x,x≠a→∃v,G v x=true):=by
    constructor
    · intro all x ne;obtain ⟨i,hi⟩:=all (e x) (e.injective.ne ne)
      obtain ⟨v,rfl⟩:=e.surjective i;exact ⟨v,(eq v x).symm.trans hi⟩
    · intro all y ne;obtain ⟨x,rfl⟩:=e.surjective y
      obtain ⟨u,hu⟩:=all x (fun xx=>ne (congrArg e xx));exact ⟨e u,(eq u x).trans hu⟩
  have outbound: (∀y,y≠e d→∃v,H y v=true) ↔ (∀x,x≠d→∃v,G x v=true):=by
    constructor
    · intro all x ne;obtain ⟨i,hi⟩:=all (e x) (e.injective.ne ne)
      obtain ⟨v,rfl⟩:=e.surjective i;exact ⟨v,(eq x v).symm.trans hi⟩
    · intro all y ne;obtain ⟨x,rfl⟩:=e.surjective y
      obtain ⟨u,hu⟩:=all x (fun xx=>ne (congrArg e xx));exact ⟨e u,(eq x u).trans hu⟩
  rw [inbound,outbound]

include eq in
theorem clique (a d:X):complete H (e a) (e d)=complete G a d:=by
  apply Bool.eq_iff_iff.mpr;simp only [complete,decide_eq_true_eq]
  constructor
  · intro ok x y xd ya ne between
    exact (eq x y).symm.trans (ok (e x) (e y) (e.injective.ne xd) (e.injective.ne ya) (e.injective.ne ne)
      (between.imp e.injective.ne e.injective.ne))
  · intro ok i j xd ya ne between
    obtain ⟨x,rfl⟩:=e.surjective i;obtain ⟨y,rfl⟩:=e.surjective j
    exact (eq x y).trans (ok x y (fun h=>xd (congrArg e h)) (fun h=>ya (congrArg e h))
      (fun h=>ne (congrArg e h)) (between.imp (fun h q=>h (congrArg e q)) (fun h q=>h (congrArg e q))))

include eq in
theorem counts (a d:X):(paths H (e a) (e d)).card=(paths G a d).card:=by
  rw [path_count,path_count]
  exact (Nat.card_congr (PermissionPathRelabel.equiv (G:=fun u v=>G u v=true) (H:=fun u v=>H u v=true) e a d
    (fun x y=>by change G x y=true ↔ H (e x) (e y)=true;rw [eq]))).symm

include eq in
theorem leaf_ (a d:X):leaf H (e a) (e d)=leaf G a d:=by
  simp only [leaf,degree e G H eq,localCount,Equiv.apply_eq_iff_eq,←Fintype.card_congr e,clique e G H eq,counts e G H eq]

#print axioms reach
#print axioms bridge
#print axioms leaf_
end Paper7.PermissionBridgeReindex
