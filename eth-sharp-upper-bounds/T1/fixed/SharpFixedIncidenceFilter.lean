import SharpFixedIncidencePair
namespace SharpETH.Fixed.Incidence
variable {L E : ℕ}

/-- The callback's increasing global index filter returns the address labels
of the original ordered bank, with no reordering on the chosen side. -/
theorem left_filter_is_bank_slice (xs : List (Occurrence L E)) (v : Fin L) :
    ((List.finRange (packed [] xs).length).filter (fun i=>decide (left xs i=v))).map
      (tagAt xs) =
    ((packed [] xs).filter (fun r=>decide (r.1=v))).map Prod.snd := by
  let ys:=packed [] xs
  calc
    _ = (((List.finRange ys.length).map ys.get).filter (fun r=>decide (r.1=v))).map Prod.snd := by
      simp only [List.filter_map,List.map_map]
      rfl
    _ = _ := by rw [List.finRange_map_get]

theorem actual_left_spins (xs : List (Occurrence L E)) (v : Fin L)
    (a : Fin E × Bool → Bool) :
    localWord (left xs) v (fun i=>a (tagAt xs i)) =
      (((packed [] xs).filter (fun r=>decide (r.1=v))).map Prod.snd).map a := by
  unfold localWord
  rw [←left_filter_is_bank_slice xs v,List.map_map]
  rfl

theorem callback_mem {N V : ℕ} (f : Fin N → Fin V) (v : Fin V) (a : Fin N → Bool) (b : Bool) :
    b ∈ localWord f v a ↔ ∃ i, f i=v ∧ a i=b := by
  unfold localWord
  rw [List.mem_map]
  exact ⟨fun ⟨i,hi,he⟩=>⟨i,of_decide_eq_true (List.mem_filter.mp hi).2,he⟩,
    fun ⟨i,hi,he⟩=>⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true hi⟩,he⟩⟩

theorem actual_right_equality (xs : List (Occurrence L E))
    (two : ∀ w : Fin E, (xs.map Prod.snd).count w=2)
    (w : Fin E) (a : Fin E × Bool → Bool) :
    (∃ c, ∀ b ∈ localWord (right xs) w (fun i=>a (tagAt xs i)), b=c) ↔
      a (w,false)=a (w,true) := by
  let e := physicalOrder xs two
  have eqAt (i : Fin (packed [] xs).length) : tagAt xs i=e i := rfl
  have left : a (w,false) ∈ localWord (right xs) w (fun i=>a (tagAt xs i)) :=
    (callback_mem ..).mpr ⟨e.symm (w,false),
      (right_is_exact_pair xs two ..).mpr (Or.inl rfl),by rw [eqAt,Equiv.apply_symm_apply]⟩
  have right_mem : a (w,true) ∈ localWord (right xs) w (fun i=>a (tagAt xs i)) :=
    (callback_mem ..).mpr ⟨e.symm (w,true),
      (right_is_exact_pair xs two ..).mpr (Or.inr rfl),by rw [eqAt,Equiv.apply_symm_apply]⟩
  constructor
  · rintro ⟨c,h⟩
    exact (h _ left).trans (h _ right_mem).symm
  · intro equal
    refine ⟨a (w,false),fun b hb=>?_⟩
    obtain ⟨i,hi,he⟩ := (callback_mem ..).mp hb
    rcases (right_is_exact_pair xs two i w).mp hi with p|p
    · rw [←he,eqAt,p,Equiv.apply_symm_apply]
    · rw [←he,eqAt,p,Equiv.apply_symm_apply,←equal]
#print axioms left_filter_is_bank_slice
#print axioms actual_left_spins
#print axioms callback_mem
#print axioms actual_right_equality
end SharpETH.Fixed.Incidence


