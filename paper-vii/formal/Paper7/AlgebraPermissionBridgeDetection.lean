import Paper7.AlgebraPermissionBridgeLayout

/-! A cut of occupied block indices in a connected input has a crossing
arc. Uniqueness of that crossing makes it an actual detected bridge. -/
namespace Paper7.PermissionBridgeDetection
open Finset PermissionBridgeReach PermissionBridgeCycles PermissionBridgeFind PermissionBridgeLayout

variable {V:Type} [Fintype V] [LinearOrder V] (G:Graph V) (level:V→ℕ) (law:Shape G level)

theorem crossing (a:V)(all:component (shadow G) a=univ) (t:ℕ) (lo hi:V)(low:level lo≤t)(high:t<level hi) :
    ∃x y,level x≤t ∧ t<level y ∧ shadow G x y=true:=by
  by_contra! absent
  have preserve(x y:V)(edge:shadow G x y=true):level x≤t ↔ level y≤t:=by
    constructor
    · intro l;by_contra! h;exact absent x y l h edge
    · intro l;by_contra! h;exact absent y x l h ((comm G x y).symm.trans edge)
  have orbit(x:V):level a≤t ↔ level x≤t:=by
    have mem:x∈component (shadow G) a:=by rw [all];exact mem_univ x
    have path:=(exact_ (shadow G) a x).mp mem
    clear mem
    induction path with | refl=>rfl | tail _ e ih=>exact ih.trans (preserve _ _ e)
  exact (Nat.not_le_of_lt high) ((orbit hi).mp ((orbit lo).mpr low))

theorem detects_of_thin
    (thin:∀t x y z w,level x≤t→t<level y→level z≤t→t<level w→shadow G x y=true→shadow G z w=true→x=z ∧ y=w) (a:V)(all:component (shadow G) a=univ) (t:ℕ) (lo hi:V)(low:level lo≤t)(high:t<level hi):
    ∃x y,isBridge G x y=true:=by
  obtain ⟨x,y,l,h,edge⟩:=crossing G level a all t lo hi low high
  refine ⟨x,y,?_⟩
  have no:y∉side G x y:=by
    intro mem
    have path:=(exact_ _ x y).mp mem
    have prop:∀z,Relation.ReflTransGen (fun i j=>removePair (shadow G) x y i j=true) x z→level z≤t:=by
      intro z walk;induction walk with
      | refl=>exact l
      | @tail m z before arc ih=>
        by_contra! high'
        simp only [removePair,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at arc
        have equal:=thin t m z x y ih high' l h arc.1 edge
        exact arc.2 (Or.inl equal)
    exact (Nat.not_le_of_lt h) (prop y path)
  simp [isBridge,edge,no]

include law in
theorem detects (a:V)(all:component (shadow G) a=univ) (t:ℕ) (lo hi:V)(low:level lo≤t)(high:t<level hi):
    ∃x y,isBridge G x y=true:=detects_of_thin G level law.thin a all t lo hi low high

include law in
theorem witness (a d:V) (h:PermissionBridgeLeaf.leaf G a d=none):∃e,find G=some e:=by
  cases got:find G with
  | some e=>exact ⟨e,rfl⟩
  | none=>
    have all:component (shadow G) a=univ:=(of_decide_eq_true (PermissionBridgeLeaf.unknown G a d h).1).1
    have vary:¬∀x,level x=level a:=fun constant=>one_block G level law a d _ constant h
    obtain ⟨b,ne⟩:=not_forall.mp vary
    have bridge:∃x y,isBridge G x y=true:=by
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact detects G level law a all (level b) b a le_rfl lt
      · exact detects G level law a all (level a) a b le_rfl gt
    obtain ⟨x,y,yes⟩:=bridge
    rw [absent G got x y] at yes;contradiction

#print axioms crossing
#print axioms detects
#print axioms witness
end Paper7.PermissionBridgeDetection
