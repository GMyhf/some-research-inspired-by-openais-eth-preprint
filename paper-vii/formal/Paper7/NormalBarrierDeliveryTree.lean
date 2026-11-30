import Paper7.NormalBarrierMatchBox

/-! A binary tree with one leaf per privately owned input and
arbitrary unmarked leaves supplies an actual balanced child edge.
The delivery consequence uses records for both directions. -/

namespace Paper7.NormalBarrier.Delivery
open DNNF
variable {I:Type} [Fintype I] [DecidableEq I]

inductive Tree (I:Type) where
  | leaf (mark:Option I)
  | branch (left right:Tree I)

def Tree.scope : Tree I→Finset I
  | .leaf none => ∅
  | .leaf (some i) => {i}
  | .branch l r => l.scope∪r.scope

def Tree.separate : Tree I→Prop
  | .leaf _ => True
  | .branch l r => Disjoint l.scope r.scope ∧ l.separate ∧ r.separate

inductive Tree.Displays : Tree I→Finset I→Prop where
  | left (l r:Tree I) : Displays (.branch l r) l.scope
  | right (l r:Tree I) : Displays (.branch l r) r.scope
  | inLeft {l r:Tree I} {S:Finset I} : Displays l S→Displays (.branch l r) S
  | inRight {l r:Tree I} {S:Finset I} : Displays r S→Displays (.branch l r) S

omit [Fintype I] in
theorem Tree.heavy (t:Tree I) (unique:t.separate) (n:ℕ) (hn:2≤n) (large:2*n<3*t.scope.card) :
    ∃S,t.Displays S ∧ n≤3*S.card ∧ 3*S.card≤2*n := by
  induction t with
  | leaf mark =>
    cases mark with
    | none => simp [scope] at large
    | some i => simp [scope] at large; omega
  | branch l r left right =>
    obtain ⟨dis,hl,hr⟩:=unique
    change 2*n<3*(l.scope∪r.scope).card at large
    rw [Finset.card_union_of_disjoint dis] at large
    by_cases a:2*n<3*l.scope.card
    · obtain ⟨S,d,h,i⟩:=left hl a
      exact ⟨S,.inLeft d,h,i⟩
    by_cases b:2*n<3*r.scope.card
    · obtain ⟨S,d,h,i⟩:=right hr b
      exact ⟨S,.inRight d,h,i⟩
    by_cases p:l.scope.card≤r.scope.card
    · exact ⟨r.scope,.right ..,by omega,by omega⟩
    · exact ⟨l.scope,.left ..,by omega,by omega⟩

theorem Tree.balanced_edge (t:Tree I) (once:t.separate) (all:t.scope=Finset.univ) (size:2≤Fintype.card I) :
    ∃S,t.Displays S ∧ Balanced (Fintype.card I) S := by
  have eq:t.scope.card=Fintype.card I:=by rw [all,Finset.card_univ]
  obtain ⟨S,edge,low,high⟩:=t.heavy once (Fintype.card I) size (by omega)
  exact ⟨S,edge,low,high⟩

end Paper7.NormalBarrier.Delivery

#print axioms Paper7.NormalBarrier.Delivery.Tree.balanced_edge
