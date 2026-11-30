import Paper7.FinitePrecisionSlotEmbedding
import Mathlib.Algebra.MvPolynomial.Rename

/-! Directional evaluation on one coordinate pin per block is precisely
the ordinary monomial coefficient for that slot assignment. -/

namespace Paper7.ProductContraction

open MvPolynomial
open scoped BigOperators

variable {G J R : Type} [CommRing R]

attribute [local instance] Classical.propDecidable

noncomputable def pinProject (s : J→G) (b : G→J) :
    MvPolynomial G R→+*MvPolynomial J R :=
  eval₂Hom C (fun i=>if s (b i)=i then X (b i) else 0)

noncomputable def maskSlots (s : J→G) (b : G→J) :
    MvPolynomial G R→+*MvPolynomial G R :=
  eval₂Hom C (fun i=>if s (b i)=i then X i else 0)

private theorem mask_monomial (s : J→G) (b : G→J) (m : G→₀ℕ) (r : R) :
    maskSlots s b (monomial m r)=
      if ∀i∈m.support,s (b i)=i then monomial m r else 0 := by
  classical
  by_cases h : ∀i∈m.support,s (b i)=i
  · rw [if_pos h,monomial_eq,map_mul,Finsupp.prod,map_prod]
    congr 1
    · simp [maskSlots]
    · apply Finset.prod_congr rfl
      intro i hi
      simp [maskSlots,h i hi]
  · rw [if_neg h,monomial_eq,map_mul,Finsupp.prod,map_prod]
    obtain ⟨i,hi,hh⟩ := not_forall.mp h |>.imp (fun i hn=>by simpa only [not_forall,exists_prop] using hn)
    have hz : maskSlots s b ((X i : MvPolynomial G R)^m i)=0 := by
      simp [maskSlots,hh,Finsupp.mem_support_iff.mp hi]
    rw [Finset.prod_eq_zero hi hz,mul_zero]

theorem coeff_pinProject (s : J↪G) (b : G→J) (hb : ∀j,b (s j)=j) (k : J→₀ℕ)
    (P : MvPolynomial G R) :
    coeff k (pinProject s b P)=coeff (k.embDomain s) P := by
  classical
  have he : (rename s : MvPolynomial J R→ₐ[R] MvPolynomial G R).toRingHom.comp (pinProject s b)=
      maskSlots s b := by
    apply MvPolynomial.ringHom_ext
    · intro r;simp [pinProject,maskSlots]
    · intro i;by_cases h : s (b i)=i <;> simp [pinProject,maskSlots,h]
  have hd : ∀i∈(k.embDomain s).support,s (b i)=i := by
    intro i hi;rw [Finsupp.support_embDomain] at hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    rw [hb]
  rw [←coeff_rename_embDomain s,show rename s (pinProject s b P)=maskSlots s b P from DFunLike.congr_fun he P]
  induction P using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [mask_monomial]
    split_ifs with hh
    · rfl
    · have hn : m≠k.embDomain s := fun h=>hh (h ▸ hd)
      simp [coeff_monomial,hn]
  | add p q hp hq => simp [hp,hq]

variable {E L U A : Type} [Fintype E] [Fintype L] [Fintype U] [Fintype A]
  [DecidableEq E] [DecidableEq L] [DecidableEq U] [DecidableEq A]

def chosen (l : E→L) (u : E→U) (ρ : ∀v,Ports l v→A) (σ : ∀v,Ports u v→A) :
    (L⊕U)↪RawPair l u A where
  toFun := Sum.elim (fun v=>.inl ⟨v,ρ v⟩) (fun v=>.inr ⟨v,σ v⟩)
  inj' := by
    apply Function.LeftInverse.injective (g:=blockOf l u)
    intro v;cases v <;> rfl

omit [Fintype A] [DecidableEq E] in
theorem ordinary_slot_coeff (l : E→L) (u : E→U) (ρ : ∀v,Ports l v→A) (σ : ∀v,Ports u v→A)
    (P : MvPolynomial (RawPair l u A) R) :
    slotValue (blockOf l u) (rawValue l u (fun v=>pin R (ρ v)) (fun v=>pin R (σ v))) P=
      coeff ((allBlocks (L⊕U)).embDomain (chosen l u ρ σ)) P := by
  let s := chosen l u ρ σ
  have h : blockMap (blockOf l u) (rawValue l u (fun v=>pin R (ρ v)) (fun v=>pin R (σ v)))=
      pinProject (R:=R) s (blockOf l u) := by
    apply MvPolynomial.ringHom_ext
    · intro r;simp [pinProject,blockMap]
    · intro i;rcases i with ⟨v,z⟩|⟨v,z⟩
      · by_cases he : z=ρ v <;> simp [s,chosen,blockMap,blockOf,rawValue,pin,pinProject,he,eq_comm]
      · by_cases he : z=σ v <;> simp [s,chosen,blockMap,blockOf,rawValue,pin,pinProject,he,eq_comm]
  rw [slotValue,h]
  exact coeff_pinProject s (blockOf l u) (by intro j;cases j <;> rfl) _ _

#print axioms coeff_pinProject
#print axioms ordinary_slot_coeff

end Paper7.ProductContraction
