import Paper7.AlgebraSignalPrice

/-! Every gate on finite words of arbitrary, independently specified widths
has a unique binary mask expansion. Shared actual register tables are
substituted before evaluating the external normalized spectral bound. -/

namespace Paper7.SignalPrice.Word

open Finset MaskRank Matrix
open scoped BigOperators Matrix

variable {I B S : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]

/-- The ANF is computed by the finite submask zeta transform. -/
noncomputable def coefficient (f : Finset B → F₂) : Finset B → F₂ := zeta B *ᵥ f

theorem involution (f : Finset B → F₂) : coefficient (coefficient f)=f := by
  rw [coefficient,coefficient,Matrix.mulVec_mulVec,zeta_sq,Matrix.one_mulVec]

theorem unique (f c : Finset B → F₂) (expansion : coefficient c=f) : c=coefficient f := by
  rw [←expansion,involution]

private theorem bit_one {z : F₂} (h : z≠0) : z=1 := by
  fin_cases z <;> first | rfl | exact False.elim (h rfl)

noncomputable def support (f : Finset B → F₂) := Finset.univ.filter fun a => coefficient f a≠0

theorem expansion (f : Finset B → F₂) (z : Finset B) :
    f z=∑a∈support f,if a⊆z then 1 else 0 := by
  classical
  rw [←congrFun (involution f) z]
  change (∑a,(if a⊆z then 1 else 0)*coefficient f a)=_
  rw [support,Finset.sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases hc : coefficient f a=0 <;> simp [hc]
  by_cases he : a⊆z <;> simp [he,bit_one hc]

variable (bits : I → Type) [∀ i,Fintype (bits i)] [∀i,DecidableEq (bits i)]

abbrev Inputs := (i : I) → Finset (bits i)

noncomputable def pack (z : Inputs bits) : Finset (Sigma bits) :=
  Finset.univ.filter (fun b => b.2∈z b.1)

noncomputable def slice (a : Finset (Sigma bits)) (i : I) : Finset (bits i) := Finset.univ.filter (fun b => ⟨i,b⟩∈a)

theorem pack_slice (a : Finset (Sigma bits)) : pack bits (slice bits a)=a := by
  classical ext ⟨i,b⟩; simp [pack,slice]

theorem slice_pack (z : Inputs bits) : slice bits (pack bits z)=z := by
  funext i; ext b; simp [pack,slice]

noncomputable def mask {T : Type} [DecidableEq T] (a z : Finset T) : F₂ := if a⊆z then 1 else 0

/-- Grouping a monomial in the flat bits by the word that owns each bit. -/
theorem group_mask (a : Finset (Sigma bits)) (z : Inputs bits) :
    mask a (pack bits z)=∏i,mask (slice bits a i) (z i) := by
  classical
  have H : a⊆pack bits z ↔ ∀i,slice bits a i⊆z i := by
    constructor
    · intro h i b hb
      exact (mem_filter.mp (h (mem_filter.mp hb).2)).2
    · intro h b hb
      exact mem_filter.mpr ⟨mem_univ _,h b.1 (mem_filter.mpr ⟨mem_univ _,hb⟩)⟩
  by_cases hh : a⊆pack bits z
  · simp [mask,hh,H.mp hh]
  · obtain ⟨i,hi⟩ := not_forall.mp (fun h => hh (H.mpr h))
    simp only [mask,if_neg hh]
    exact (Finset.prod_eq_zero (mem_univ i) (if_neg hi)).symm

noncomputable def gateSupport (f : Inputs bits → F₂) := support (fun a => f (slice bits a))

/-- No independence of register functions is required. In particular all
registers may simultaneously depend on all the same external input axes. -/
theorem substitution (f : Inputs bits → F₂) (z : Inputs bits) :
    f z=∑a∈gateSupport bits f,∏i,mask (slice bits a i) (z i) := by
  have h := expansion (fun a => f (slice bits a)) (pack bits z)
  rw [slice_pack] at h
  exact h.trans (sum_congr rfl fun a _ => group_mask bits a z)

theorem gate_price [Fintype S] {X : Format S} (P : Spectral S) (f : Inputs bits → F₂)
    (register : (i : I) → Labels X → Finset (bits i)) :
    P.value X (fun t => f (fun i => register i t)) ≤
      ∑a∈gateSupport bits f,∏i,P.value X (fun t => mask (slice bits a i) (register i t)) := by
  let A (a : Finset (Sigma bits)) (i : I) : Array X := fun t => mask (slice bits a i) (register i t)
  have he : (fun t => f (fun i => register i t))=∑a∈gateSupport bits f,∏i,A a i := by
    funext t
    simpa [A,Finset.sum_apply,Finset.prod_apply] using substitution bits f (fun i => register i t)
  rw [he]
  exact (sum_bound P _ _).trans (sum_le_sum fun a _ => product_bound P Finset.univ (A a))

theorem merge {T : Type} [DecidableEq T] (a b z : Finset T) :
    mask a z*mask b z=mask (a∪b) z := by
  by_cases ha : a⊆z <;> by_cases hb : b⊆z <;> simp [mask,ha,hb,Finset.union_subset_iff]

#print axioms involution
#print axioms unique
#print axioms expansion
#print axioms substitution
#print axioms gate_price
#print axioms merge

end Paper7.SignalPrice.Word
