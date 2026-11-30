import Paper7.FinitePrecisionSlotSegments

/-! Reserve one distinct four-seat segment for each original physical
wire in its own ordered word class. Every remaining pair of slots is
assigned to a genuine regular signed unit. -/

namespace Paper7.ExposureSeats

open SourceSeats Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {k r b:ℕ}

def segmentChart (k r b:ℕ) : Segment k r b ≃ Cell (k+2) r × (Copies b × Slot k) where
  toFun w:=(cell (seat w 0),w.1.2,w.2)
  invFun u:=((turn (pos u.2.2 0) u.1,u.2.1),u.2.2)
  left_inv w:=by rcases w with ⟨⟨c,p⟩,j⟩;simp [cell,seat,turn_turn]
  right_inv w:=by rcases w with ⟨c,p,j⟩;simp [cell,seat,turn_turn]

theorem segment_card (c:Cell (k+2) r) :
    Fintype.card {w:Segment k r b // cell (seat w 0)=c}=b*4*2^k := by
  let e : {w:Segment k r b // cell (seat w 0)=c} ≃ Copies b×Slot k := {
    toFun :=fun w=>((segmentChart k r b) w.val).2
    invFun :=fun u=>⟨(segmentChart k r b).symm (c,u),congrArg Prod.fst ((segmentChart k r b).apply_symm_apply _)⟩
    left_inv :=fun w=>by
      apply Subtype.ext;apply (segmentChart k r b).injective;rw [Equiv.apply_symm_apply]
      exact Prod.ext w.property.symm rfl
    right_inv :=fun u=>congrArg Prod.snd ((segmentChart k r b).apply_symm_apply (c,u)) }
  rw [Fintype.card_congr e];simp

variable {E:Type}
section Reservation
variable [Fintype E] (old:E×Bool→Cell (k+2) r)
  (room:∀c,Fintype.card (Fibre old c)≤b*4*2^k)

noncomputable def perClass (c:Cell (k+2) r) : Fibre old c ↪ Fibre (fun w:Segment k r b=>cell (seat w 0)) c :=
  Classical.choice (Function.Embedding.nonempty_of_card_le ((room c).trans_eq (segment_card c).symm))

noncomputable def reserve : (E×Bool) ↪ Segment k r b where
  toFun e:=(perClass old room (old e) ⟨e,rfl⟩).val
  inj' :=by
    intro x y he
    have hx:cell (seat (perClass old room (old x) ⟨x,rfl⟩).val 0)=old x:=(perClass old room (old x) ⟨x,rfl⟩).property
    have hy:cell (seat (perClass old room (old y) ⟨y,rfl⟩).val 0)=old y:=(perClass old room (old y) ⟨y,rfl⟩).property
    have eq:old x=old y:=hx.symm.trans ((congrArg (fun u=>cell (seat u 0)) he).trans hy)
    let u:Fibre old (old x):=⟨y,eq.symm⟩
    have h' (c:Cell (k+2) r) (z:Fibre old c) (e:c=old x) :
        (perClass old room c z).val=(perClass old room (old x) ⟨z.val,z.property.trans e⟩).val:=by subst c;rfl
    have hf:(perClass old room (old x) ⟨x,rfl⟩).val=(perClass old room (old x) u).val:=
      he.trans (h' (old y) ⟨y,rfl⟩ eq.symm)
    exact congrArg Subtype.val ((perClass old room (old x)).injective (Subtype.ext hf))

theorem reserved_cell (e:E×Bool) : cell (seat (reserve old room e) 0)=old e := (perClass old room _ _).property

end Reservation

variable (slots:E×Bool ↪ Segment k r b) (good:∀e,Core (cell (seat (slots e) 0)))

abbrev Vacant := {w:Segment k r b // w∉Set.range slots}

noncomputable def segments : ((E×Bool) ⊕ Vacant slots) ≃ Segment k r b :=
  (Equiv.sumCongr (Equiv.ofInjective slots slots.injective) (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range slots))

theorem segments_old (e:E×Bool) : segments slots (.inl e)=slots e := rfl
theorem segments_free (w:Vacant slots) : segments slots (.inr w)=w.val := rfl

include good in
theorem vacant_swap (w:Vacant slots) : swapSeg w.val∉Set.range slots := by
  rintro ⟨e,he⟩
  apply w.property;refine ⟨e,?_⟩
  have h:=swapSeg_core (slots e) (good e)
  rw [he,swapSeg_twice] at h
  exact he.trans h.symm

noncomputable def opposite : Vacant slots ≃ Vacant slots where
  toFun w:=⟨swapSeg w.val,vacant_swap slots good w⟩
  invFun w:=⟨swapSeg w.val,vacant_swap slots good w⟩
  left_inv _:=Subtype.ext (swapSeg_twice _)
  right_inv _:=Subtype.ext (swapSeg_twice _)

def smallOffset : (Fin 2×Bool) ≃ Fin 4 where
  toFun u:=if u.2 then oddOffset u.1 else evenOffset u.1
  invFun q:=(⟨q.val/2,by have:=q.isLt;omega⟩,decide (q.val%2=1))
  left_inv q:=by rcases q with ⟨i,b⟩;fin_cases i <;> cases b <;> rfl
  right_inv q:=by fin_cases q <;> rfl

/-- A regular unit's free end is at an even slot and its clause end
is at the next odd position in the zero-orientation paired segment. -/
noncomputable def regular : ((Vacant slots×Fin 2)×Bool) ≃ (Vacant slots × Fin 4) where
  toFun u:=(if u.2 then opposite slots good u.1.1 else u.1.1,smallOffset (u.1.2,u.2))
  invFun z:=let u:=smallOffset.symm z.2
            ((if u.2 then (opposite slots good).symm z.1 else z.1,u.1),u.2)
  left_inv z:=by rcases z with ⟨⟨w,j⟩,c⟩;cases c <;> simp
  right_inv z:=by obtain ⟨⟨j,c⟩,hz⟩:=smallOffset.surjective z.2
                  rcases z with ⟨w,z⟩;dsimp only at hz;subst z;cases c <;> simp

theorem regular_column (w:Vacant slots) (j:Fin 2) :
    (cell (seat (regular slots good ((w,j),true)).1.val (regular slots good ((w,j),true)).2)).2=
      (cell (seat (regular slots good ((w,j),false)).1.val (regular slots good ((w,j),false)).2)).2 :=
  pair_col_word w.val j

#print axioms reserved_cell
#print axioms segments_old
#print axioms regular_column

end Paper7.ExposureSeats
