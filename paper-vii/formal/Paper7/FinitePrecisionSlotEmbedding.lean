import Paper7.FinitePrecisionSpecialColors

/-! Linear substitution of independent ordinary variables: ordinary
slots copy their variables, the special slot receives the negative sum,
and all remaining raw slots receive zero. -/

namespace Paper7.ProductContraction

open MvPolynomial
open scoped BigOperators

variable {J A R S : Type} [Fintype J] [Fintype A] [DecidableEq A] [CommRing R] [CommRing S]

attribute [local instance] Classical.propDecidable

omit [Fintype J] [Fintype A] [DecidableEq A] in
theorem ordinary_injective : Function.Injective (ordinary (J:=J) (A:=A)) :=
  fun _ _ h=>funext fun i=>Sum.inr.inj (congrFun h i)

omit [Fintype J] [Fintype A] [DecidableEq A] in
theorem ordinary_ne_special (c : Bool) (hJ : Nonempty J) (ρ : J→A) : ordinary ρ≠special c := by
  intro he;obtain ⟨i⟩ := hJ;exact Sum.noConfusion (congrFun he i)

noncomputable def slotLift (c : Bool) (f : (J→A)→R) (z : J→Bool⊕A) : R :=
  if z=special c then -∑i,f i else if h : ∃i,ordinary i=z then f h.choose else 0

theorem lift_pin (c : Bool) (hJ : Nonempty J) (ρ : J→A) (z : J→Bool⊕A) :
    slotLift c (pin R ρ) z=contrastTable c ρ z := by
  classical
  by_cases hs : z=special c
  · subst z;simp [slotLift,contrastTable,pin,Ne.symm (ordinary_ne_special c hJ ρ)]
  · by_cases ho : ∃i,ordinary i=z
    · have h : ho.choose=ρ ↔ z=ordinary ρ := by
        exact ⟨fun e=>ho.choose_spec.symm.trans (congrArg ordinary e),fun e=>ordinary_injective (ho.choose_spec.trans e)⟩
      simp [slotLift,hs,ho,contrastTable,pin,h]
    · have hz : z≠ordinary ρ := fun h=>ho ⟨ρ,h.symm⟩
      simp [slotLift,hs,ho,contrastTable,pin,hz]

theorem lift_map (φ : R→+*S) (c : Bool) (f : (J→A)→R) (z : J→Bool⊕A) :
    φ (slotLift c f z)=slotLift c (fun i=>φ (f i)) z := by
  unfold slotLift;split_ifs <;> simp

theorem lift_mul (a : R) (c : Bool) (f : (J→A)→R) (z : J→Bool⊕A) :
    slotLift c (fun i=>f i*a) z=slotLift c f z*a := by
  unfold slotLift;split_ifs <;> simp [Finset.sum_mul]

variable {E V L U : Type} [Fintype E] [DecidableEq E] [Fintype L] [Fintype U]
  [DecidableEq V] [DecidableEq L] [DecidableEq U]

noncomputable def liftInputs (l : E→L) (u : E→U) (x : RawPair l u A→R) : RawPair l u (Bool⊕A)→R :=
  rawValue l u (fun v=>slotLift false (fun i=>x (.inl ⟨v,i⟩)))
    (fun v=>slotLift true (fun i=>x (.inr ⟨v,i⟩)))

noncomputable def slotSubst (l : E→L) (u : E→U) :
    MvPolynomial (RawPair l u (Bool⊕A)) R→+*MvPolynomial (RawPair l u A) R :=
  eval₂Hom C (liftInputs l u X)

omit [DecidableEq E] in
theorem subst_preserves_directions (l : E→L) (u : E→U) (hl : ∀v,Nonempty (Ports l v))
    (hu : ∀v,Nonempty (Ports u v)) (ρ : ∀v,Ports l v→A) (σ : ∀v,Ports u v→A)
    (P : MvPolynomial (RawPair l u (Bool⊕A)) R) :
    slotValue (blockOf l u) (rawValue l u (fun v=>pin R (ρ v)) (fun v=>pin R (σ v))) (slotSubst l u P)=
      slotValue (blockOf l u) (rawValue l u (fun v=>contrastTable false (ρ v)) (fun v=>contrastTable true (σ v))) P := by
  let b0 := blockMap (blockOf l u) (rawValue l u (fun v=>pin R (ρ v)) (fun v=>pin R (σ v)))
  let b1 := blockMap (blockOf l u) (rawValue l u (fun v=>contrastTable (R:=R) false (ρ v)) (fun v=>contrastTable true (σ v)))
  have hraw {K : Type} [Fintype K] (hK : Nonempty K) (c : Bool) (t : K→A) (v : L⊕U) (z : K→Bool⊕A) :
      slotLift c (fun j=>C (pin R t j)*X v) z=C (contrastTable c t z)*X v := by
    rw [lift_mul,←lift_map, lift_pin c hK]
  have he : b0.comp (slotSubst l u)=b1 := by
    apply MvPolynomial.ringHom_ext
    · intro r;simp [b0,b1,blockMap,slotSubst]
    · intro i
      simp only [RingHom.comp_apply,slotSubst,eval₂Hom_X']
      rcases i with ⟨v,z⟩|⟨v,z⟩
      · change b0 (slotLift false (fun i=>X (Sum.inl ⟨v,i⟩)) z)=b1 (X (.inl ⟨v,z⟩))
        rw [lift_map]
        simpa [b0,b1,rawValue,blockOf,blockMap] using hraw (hl v) false (ρ v) (.inl v) z
      · change b0 (slotLift true (fun i=>X (Sum.inr ⟨v,i⟩)) z)=b1 (X (.inr ⟨v,z⟩))
        rw [lift_map]
        simpa [b0,b1,rawValue,blockOf,blockMap] using hraw (hu v) true (σ v) (.inr v) z
  exact congrArg (coeff _) (DFunLike.congr_fun he P)

def ordinarySlots (l : E→L) (u : E→U) (P : MvPolynomial (RawPair l u A) R) : Prop :=
  ∀ (ρ : ∀v,Ports l v→A) (σ : ∀v,Ports u v→A),
    slotValue (blockOf l u) (rawValue l u (fun v=>pin R (ρ v)) (fun v=>pin R (σ v))) P=
      if assignment l ρ=assignment u σ then 1 else 0

#print axioms subst_preserves_directions

end Paper7.ProductContraction
