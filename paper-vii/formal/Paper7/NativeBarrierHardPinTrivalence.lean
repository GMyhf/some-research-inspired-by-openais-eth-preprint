import Paper7.NativeBarrierHardPinComb

namespace Paper7.NativeHardPins.Comb
def left (q:Fin (k+1)):Edge (k+3):=
  if h:q.val=0 then .inl 0 else .inr ⟨q.val-1,by omega⟩
def right (q:Fin (k+1)):Edge (k+3):=
  if h:q.val=k then .inl (Fin.last (k+2)) else .inr ⟨q.val,by omega⟩
def center (q:Fin (k+1)):Edge (k+3):=.inl (middle q)

theorem left_attached (q:Fin (k+1)):attached (k+3) q (left q):=by
  unfold left;split
  · next h=>change external (k+3) 0=q;rw [first_at];exact Fin.ext h.symm
  · exact Or.inr (Fin.ext (by change q.val-1+1=q.val;omega))
theorem right_attached (q:Fin (k+1)):attached (k+3) q (right q):=by
  unfold right;split
  · next h=>change external (k+3) (Fin.last (k+2))=q;rw [last_at];exact Fin.ext h.symm
  · exact Or.inl (Fin.ext rfl)

theorem three (q:Fin (k+1)) (e:Edge (k+3)):
    attached (k+3) q e ↔ e=left q ∨ e=center q ∨ e=right q:=by
  constructor
  · intro a;cases e with
    | inl i=>
      change external (k+3) i=q at a
      have val:=congrArg Fin.val a
      change min (i.val-1) k=q.val at val
      by_cases zero:i.val=0
      · left;rw [left,dif_pos (show q.val=0 by omega)];exact congrArg Sum.inl (Fin.ext zero)
      by_cases last:i.val=k+2
      · right;right;rw [right,dif_pos (show q.val=k by omega)];exact congrArg Sum.inl (Fin.ext last)
      · right;left;apply congrArg Sum.inl;apply Fin.ext;change i.val=q.val+1;omega
    | inr j=>
      rcases a with a|a
      · have val:=congrArg Fin.val a;change j.val=q.val at val
        right;right;rw [right,dif_neg (show q.val≠k by omega)];exact congrArg Sum.inr (Fin.ext val)
      · have val:=congrArg Fin.val a;change j.val+1=q.val at val
        left;rw [left,dif_neg (show q.val≠0 by omega)];exact congrArg Sum.inr (Fin.ext (by change j.val=q.val-1;omega))
  · rintro (rfl|rfl|rfl)
    · exact left_attached q
    · exact middle_at q
    · exact right_attached q

theorem distinct (q:Fin (k+1)) : left q≠center q ∧ left q≠right q ∧ center q≠right q:=by
  unfold left right center
  split <;>split <;>simp only [ne_eq,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,
    not_false_eq_true,true_and,and_true] <;>simp only [Fin.ext_iff,middle,Fin.val_zero,Fin.val_last] <;>omega

theorem degree_three (q:Fin (k+1)):@Fintype.card {e:Edge (k+3)//attached (k+3) q e} (Fintype.ofFinite _)=3:=by
  classical
  have s:Finset.univ.filter (attached (k+3) q)={left q,center q,right q}:=by ext e;simp [three]
  rw [Fintype.card_subtype,s];have h:=distinct q;simp [h.1,h.2.1,h.2.2]

end Paper7.NativeHardPins.Comb
#print axioms Paper7.NativeHardPins.Comb.degree_three

