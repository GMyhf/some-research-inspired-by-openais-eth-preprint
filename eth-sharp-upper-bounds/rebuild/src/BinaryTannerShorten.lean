import BinaryTannerRows

namespace ETHSharpOuter.BinaryTanner

section
variable {R C E : Type*} [Fintype C] [Fintype E] [DecidableEq E]

def shortRows (Q : R → E → Bool) (e : C ↪ E) : R → C → Bool :=
  fun r c => Q r (e c)

def zeroLift (e : C ↪ E) (w : C → Bool) : E → Bool :=
  fun z => decide (∃ c, e c=z ∧ w c=true)

omit [Fintype E] in
@[simp] theorem zeroLift_read (e : C ↪ E) (w : C → Bool) (c : C) :
    zeroLift e w (e c)=w c := by
  simp [zeroLift,e.injective.eq_iff]

omit [Fintype E] in
theorem zeroLift_unoccupied (e : C ↪ E) (w : C → Bool) (z : E) (h : ∀ c, e c≠z) :
    zeroLift e w z = false := by simp [zeroLift,h]

theorem support_multiply_zeroLift (e : C ↪ E) (w : C → Bool) (row : E → Bool) :
    support (fun z => row z && zeroLift e w z) = (support (fun c => row (e c) && w c)).image e := by
  ext z
  by_cases h : ∃ c, e c=z
  · obtain ⟨c,rfl⟩ := h
    simp [support, e.injective.eq_iff]
  · have n : ∀ c, e c≠z := by simpa only [not_exists] using h
    simp [support,zeroLift_unoccupied e w z n,n]

theorem zeroLift_weight (e : C ↪ E) (w : C → Bool) : weight (zeroLift e w)=weight w := by
  have p := support_multiply_zeroLift e w (fun _ => true)
  simp only [Bool.true_and] at p
  unfold weight
  rw [p,Finset.card_image_of_injective _ e.injective]

theorem shortened_codeword_iff (Q : R → E → Bool) (e : C ↪ E) (w : C → Bool) :
    IsCodeword (shortRows Q e) w ↔ IsCodeword Q (zeroLift e w) := by
  have h (r : R) :
      ((Finset.univ.filter fun z => Q r z && zeroLift e w z)).card =
        (Finset.univ.filter fun c => (shortRows Q e) r c && w c).card := by
    have eq_ := congrArg Finset.card (support_multiply_zeroLift e w (Q r))
    rw [Finset.card_image_of_injective _ e.injective] at eq_
    exact eq_
  simp only [IsCodeword, h]

theorem shortRows_weight_le (Q : R → E → Bool) (e : C ↪ E) (r : R) :
    weight (shortRows Q e r) ≤ weight (Q r) := by
  have hs : (support (shortRows Q e r)).image e ⊆ support (Q r) := by
    intro z hz
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
    simpa only [mem_support, shortRows] using hc
  apply le_trans _ (Finset.card_le_card hs)
  unfold weight
  rw [Finset.card_image_of_injective _ e.injective]

theorem shortened_distance {V P : Type*} [Fintype V] [Fintype P] [DecidableEq V] [DecidableEq P]
    (G : PortGraph V P) (Q : R → P → Bool) (e : C ↪ V×P)
    (hV : 0 < Fintype.card V) (hP : 0 < Fintype.card P)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hQ : HasRelativeDistance Q δ) (hG : G.HasMixing ε)
    (w : C → Bool) (hw : IsCodeword (shortRows (actualRows G Q) e) w) (hw0 : w≠zeroWord) :
    (Fintype.card V : ℝ) * Fintype.card P * δ * (δ - ε) ≤ (weight w : ℝ) := by
  let x:= zeroLift e w
  have nc : x≠zeroWord := by
    intro hx
    apply hw0
    funext c
    have h := congrFun hx (e c)
    simpa [x,zeroWord] using h
  have ex : IsCodeword (actualRows G Q) x := (shortened_codeword_iff _ e w).mp hw
  have hh := G.tanner_distance hV hP hδ hQ hG x ((actualRows_codeword_iff G Q x).mp ex) nc
  simpa [x,zeroLift_weight] using hh

end
#print axioms zeroLift_weight
#print axioms shortened_codeword_iff
#print axioms shortRows_weight_le
#print axioms shortened_distance
end ETHSharpOuter.BinaryTanner

