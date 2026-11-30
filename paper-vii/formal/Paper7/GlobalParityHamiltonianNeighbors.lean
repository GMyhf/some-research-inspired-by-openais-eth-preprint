import Paper7.GlobalParityHamiltonianLevels

/-! Classify the consecutive pairs in the complete keyed enumeration,
including skipped occurrences and every empty block. -/
namespace Paper7.GlobalParityHamiltonianGraph.Table
open Equiv
variable {n m h:ℕ} (T:Table n m h) (o:Fin h→Bool)
abbrev Adj (x y:Vertex n m h):Prop:=GlobalParitySortedCycle.Neighbor (T.key o) x y
theorem mark_mark {i j:Fin (n+m+3)} (nb:T.Adj o (mark i) (mark j)):
    j.val=i.val+1 ∧ ∀p,T.group_ o p≠i.val:=by
  have not_eq:i≠j:=by rintro rfl;exact nb.1.false
  have lt:i.val<j.val:=lt_of_le_of_ne (T.level_mono o nb.1.le) (fun eq=>not_eq (Fin.ext eq))
  obtain ⟨v,eq,succ⟩:=T.nextLevel o nb lt
  have same:j=v:=Sum.inl.inj eq;subst v
  refine ⟨succ,?_⟩;intro p inside
  have enters:=T.beforeSlot o p 0 i inside.symm
  exact T.none_between o nb enters (T.lt_of_level o (show T.group_ o p<j.val by rw [inside];exact lt))
theorem mark_slot {i:Fin (n+m+3)} {p:Fin h} {b:Fin 3} (nb:T.Adj o (mark i) (atSlot o p b)):
    T.group_ o p=i.val ∧ b=0 ∧ ∀q,T.group_ o q=i.val → p≤q:=by
  have le:i.val≤T.group_ o p:=T.level_mono o nb.1.le
  have g:T.group_ o p=i.val:=by
    apply le_antisymm _ le;by_contra! gt
    obtain ⟨_,bad,_⟩:=T.nextLevel o nb gt;simp [atSlot,port,mark] at bad
  refine ⟨g,T.start_phase o nb (T.beforeSlot o p 0 i g.symm),?_⟩;intro q same
  by_contra! before
  exact T.none_between o nb (T.beforeSlot o q 0 i same.symm) ((T.slot_lt_iff o q p 0 b (same.trans g.symm)).mpr (.inl before))
theorem slot_mark {i:Fin (n+m+3)} {p:Fin h} {b:Fin 3} (nb:T.Adj o (atSlot o p b) (mark i)):
    i.val=T.group_ o p+1 ∧ b=2 ∧ ∀q,T.group_ o q=T.group_ o p → q≤p:=by
  have le:T.group_ o p ≤ i.val:=T.level_mono o nb.1.le
  have diff:T.group_ o p < i.val:=lt_of_le_of_ne le (fun eq=>nb.1.asymm (T.beforeSlot o p b i eq.symm))
  obtain ⟨v,eq,at_⟩:=T.nextLevel o nb diff
  have same:i=v:=Sum.inl.inj eq;subst v
  refine ⟨at_,T.end_phase o nb (T.lt_of_level o (x:=atSlot o p 2) (y:=mark i) diff),?_⟩
  intro q gr;by_contra! gt
  have lower: T.key o (atSlot o p b)<T.key o (atSlot o q 0):=(T.slot_lt_iff o p q b 0 gr.symm).mpr (.inl gt)
  exact T.none_between o nb lower (T.lt_of_level o (x:=atSlot o q 0) (y:=mark i) (show T.group_ o q < i.val by rw [gr];exact diff))
theorem slot_slot {p q:Fin h} {a b:Fin 3} (nb:T.Adj o (atSlot o p a) (atSlot o q b)):
    T.group_ o p=T.group_ o q ∧
    ((p=q ∧ a.val+1=b.val) ∨
      (p<q ∧ a=2 ∧ b=0 ∧ ∀r,T.group_ o r=T.group_ o p→p<r→q≤r)):=by
  have le:T.group_ o p≤T.group_ o q:=T.level_mono o nb.1.le
  have same:T.group_ o p=T.group_ o q:=by
    apply le_antisymm le;by_contra! gt
    obtain ⟨_,bad,_⟩:=T.nextLevel o nb gt;simp [atSlot,port,mark] at bad
  refine ⟨same,?_⟩
  rcases (T.slot_lt_iff o p q a b same).mp nb.1 with before|⟨rfl,lt⟩
  · right
    have low (i j:Fin 3):T.key o (atSlot o p i)<T.key o (atSlot o q j):=(T.slot_lt_iff o p q i j same).mpr (.inl before)
    refine ⟨before,T.end_phase o nb (low ..),T.start_phase o nb (low ..),?_⟩
    intro r compatible pr;by_contra! rq
    exact T.none_between o nb ((T.slot_lt_iff o p r a 0 compatible.symm).mpr (.inl pr))
      ((T.slot_lt_iff o r q 0 b (compatible.trans same)).mpr (.inl rq))
  · left;refine ⟨rfl,?_⟩;change a.val<b.val at lt
    let s:Fin 3:=⟨a.val+1,lt_of_le_of_lt lt b.isLt⟩
    by_contra! gap
    have low:a<s:=by change a.val<a.val+1;omega
    have high:s<b:=by change a.val+1<b.val;omega
    exact T.none_between o nb ((T.slot_lt_iff o p p a s rfl).mpr (.inr ⟨rfl,low⟩))
      ((T.slot_lt_iff o p p s b rfl).mpr (.inr ⟨rfl,high⟩))
#print axioms mark_mark
#print axioms slot_slot
end Paper7.GlobalParityHamiltonianGraph.Table

