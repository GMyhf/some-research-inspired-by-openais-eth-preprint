import Paper7.DegreeThreePlaneTraceSteps

/-! Every uncut old label and every true/false slot of a distinct
physical crossbar has a precise address after the complete split phase. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace
open PlaneCross PlaneCross.Physical
open scoped Classical
variable {L:Type} {W:Wired L} {C:Code L}
theorem deck_slots (C:Code L) (tr:ℕ→L) (k:ℕ):(deckCode C tr k).m=C.m+4*k:=by
  induction k with
  | zero=>simp [deckCode]
  | succ k ih=>change (deckCode C tr k).m+4=_;rw [ih];omega

theorem keep_inj (k:ℕ):Function.Injective (@Series.keep L k):=by
  induction k with
  | zero=>exact fun _ _ h=>h
  | succ k ih=>exact fun _ _ h=>ih (Sum.inl.inj h)
theorem shade_ne_keep (k:ℕ) (i:Fin k) (b:Bool) (l:L):Series.shade k i b≠Series.keep k l:=by
  induction k with
  | zero=>exact Fin.elim0 i
  | succ k ih=>
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [Series.shade,Series.keep,Fin.lastCases_last,ne_eq,not_false_eq_true,reduceCtorEq]
    · simp only [Series.shade,Series.keep,Fin.lastCases_castSucc,ne_eq];exact fun eq=>ih j (Sum.inl.inj eq)

theorem deck_keep (R:View W C) (tr:ℕ→L) (l:L) (k:ℕ) (untouched:∀j<k,tr j≠l):
    (deckCode C tr k).mark (Series.keep k l)=C.mark l:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    have n:(deckCode C tr k).mark (Series.keep k l)≠(deckCode C tr k).mark (Series.keep k (tr k)):=by
      intro eq;exact untouched k (by omega) (keep_inj k (mark_inj (deckView R tr k) eq)).symm
    change (if _ then _ else (deckCode C tr k).mark (Series.keep k l))=C.mark l
    rw [if_neg n];exact ih (fun j h=>untouched j (by omega))

theorem deck_shade (R:View W C) (tr:ℕ→L) (k:ℕ) (i:Fin k) (b:Bool):
    (deckCode C tr k).mark (Series.shade k i b)=C.m+4*i.val+(if b then 1 else 2):=by
  induction k with
  | zero=>exact Fin.elim0 i
  | succ k ih=>
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [Series.shade,Fin.lastCases_last,Fin.val_last]
      change (deckCode C tr k).m+_= _
      rw [deck_slots]
    · simp only [Series.shade,Fin.lastCases_castSucc]
      have n:(deckCode C tr k).mark (Series.shade k j b)≠(deckCode C tr k).mark (Series.keep k (tr k)):=
        fun h=>shade_ne_keep k j b (tr k) (mark_inj (deckView R tr k) h)
      change (if _ then _ else (deckCode C tr k).mark (Series.shade k j b))=_
      rw [if_neg n];exact ih j

theorem splits_distinct (R:View W C) (tr:ℕ→L) (k:ℕ) (uniq:Function.Injective (fun j:Fin k=>tr j.val)):
    splits C tr k=List.ofFn (fun j:Fin k=>.single (C.mark (tr j.val))):=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    have prev:Function.Injective (fun j:Fin k=>tr j.val):=fun a b h=>Fin.ext (congrArg (Fin.val:Fin (k+1)→ℕ) (@uniq a.castSucc b.castSucc h))
    have free:∀j<k,tr j≠tr k:=by
      intro j hj same;have eq:=@uniq ⟨j,by omega⟩ (Fin.last k) same
      have bad:j=k:=congrArg Fin.val eq;omega
    rw [splits,ih prev,deck_keep R tr (tr k) k free,List.ofFn_succ' (fun j:Fin (k+1)=>Op.single (C.mark (tr j.val)))]
    rw [List.concat_eq_append];rfl
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace.splits_distinct
