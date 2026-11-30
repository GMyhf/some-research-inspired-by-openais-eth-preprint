import Paper7.HamiltonianClock
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Cycle-cover selections on a genuine simple directed support are in
bijection with the supported permutations. This also gives the bipartite
perfect-matching interpretation and preserves arbitrary edge weights. -/

namespace Paper7.MatchingPermutation

open Equiv
open scoped BigOperators

variable {V E : Type}

def Cover (src dst : E → V) (z : E → Bool) : Prop :=
  (∀ v, ∃! e, src e=v ∧ z e=true) ∧ (∀ v, ∃! e, dst e=v ∧ z e=true)

noncomputable def chosen (src dst : E → V) (z : E → Bool)
    (hz : Cover src dst z) (v : V) : E := (hz.1 v).choose

theorem chosen_spec (src dst : E → V) (z : E → Bool)
    (hz : Cover src dst z) (v : V) : src (chosen src dst z hz v)=v ∧
      z (chosen src dst z hz v)=true := (hz.1 v).choose_spec.1

theorem chosen_unique (src dst : E → V) (z : E → Bool)
    (hz : Cover src dst z) (v : V) (e : E) (he : src e=v ∧ z e=true) :
    e=chosen src dst z hz v := (hz.1 v).choose_spec.2 e he

theorem next_bijective (src dst : E → V) (z : E → Bool) (hz : Cover src dst z) :
    Function.Bijective (fun v => dst (chosen src dst z hz v)) := by
  constructor
  · intro a b he
    have ha := chosen_spec src dst z hz a
    have hb := chosen_spec src dst z hz b
    have hx : chosen src dst z hz a=chosen src dst z hz b :=
      (hz.2 (dst (chosen src dst z hz b))).unique ⟨he,ha.2⟩ ⟨rfl,hb.2⟩
    exact ha.1.symm.trans ((congrArg src hx).trans hb.1)
  · intro v
    obtain ⟨e,he,_⟩ := hz.2 v
    refine ⟨src e,?_⟩
    change dst (chosen src dst z hz (src e))=v
    rw [← chosen_unique src dst z hz (src e) e ⟨rfl,he.2⟩]
    exact he.1

noncomputable def perm (src dst : E → V) (z : E → Bool) (hz : Cover src dst z) : Perm V :=
  Equiv.ofBijective (fun v => dst (chosen src dst z hz v)) (next_bijective src dst z hz)

def Allowed (src dst : E → V) (f : Perm V) : Prop :=
  ∀ v, ∃ e, src e=v ∧ dst e=f v

theorem perm_allowed (src dst : E → V) (z : E → Bool) (hz : Cover src dst z) :
    Allowed src dst (perm src dst z hz) := by
  intro v
  exact ⟨chosen src dst z hz v,(chosen_spec src dst z hz v).1,rfl⟩

variable [DecidableEq V]

def selection (src dst : E → V) (f : Perm V) : E → Bool :=
  fun e => decide (dst e=f (src e))

theorem selection_cover (src dst : E → V)
    (simple : Function.Injective (fun e => (src e,dst e)))
    (f : Perm V) (hf : Allowed src dst f) : Cover src dst (selection src dst f) := by
  constructor
  · intro v
    obtain ⟨e,he⟩ := hf v
    refine ⟨e,⟨he.1,by simp [selection,he]⟩,?_⟩
    intro a ha
    have hd : dst a=f (src a) := by simpa [selection] using ha.2
    apply simple
    exact Prod.ext (ha.1.trans he.1.symm) ((hd.trans (congrArg f ha.1)).trans he.2.symm)
  · intro v
    obtain ⟨e,he⟩ := hf (f.symm v)
    have hde : dst e=v := by rw [he.2,f.apply_symm_apply]
    refine ⟨e,⟨hde,by simp [selection,he]⟩,?_⟩
    intro a ha
    have hd : dst a=f (src a) := by simpa [selection] using ha.2
    have hs : src a=src e := by
      apply f.injective
      rw [← hd,ha.1,he.1,f.apply_symm_apply]
    exact simple (Prod.ext hs (ha.1.trans hde.symm))

theorem perm_selection (src dst : E → V)
    (simple : Function.Injective (fun e => (src e,dst e)))
    (f : Perm V) (hf : Allowed src dst f) :
    perm src dst (selection src dst f) (selection_cover src dst simple f hf)=f := by
  ext v
  let e := chosen src dst (selection src dst f) (selection_cover src dst simple f hf) v
  have hs := chosen_spec src dst (selection src dst f) (selection_cover src dst simple f hf) v
  change dst e=f v
  have hd : dst e=f (src e) := by simpa only [selection,decide_eq_true_eq] using hs.2
  rw [hd,hs.1]

omit [DecidableEq V] in
theorem selected_iff (src dst : E → V)
    (simple : Function.Injective (fun e => (src e,dst e)))
    (z : E → Bool) (hz : Cover src dst z) (e : E) :
    dst e=perm src dst z hz (src e) ↔ z e=true := by
  constructor
  · intro hd
    have hs := chosen_spec src dst z hz (src e)
    have he : e=chosen src dst z hz (src e) := simple (Prod.ext hs.1.symm hd)
    rw [he]
    exact hs.2
  · intro he
    change dst e=dst (chosen src dst z hz (src e))
    exact congrArg dst (chosen_unique src dst z hz (src e) e ⟨rfl,he⟩)

theorem selection_perm (src dst : E → V)
    (simple : Function.Injective (fun e => (src e,dst e)))
    (z : E → Bool) (hz : Cover src dst z) : selection src dst (perm src dst z hz)=z := by
  funext e
  apply Bool.eq_iff_iff.mpr
  simp only [selection,decide_eq_true_eq,selected_iff src dst simple z hz e]

noncomputable def coverEquiv (src dst : E → V)
    (simple : Function.Injective (fun e => (src e,dst e))) :
    {z : E → Bool // Cover src dst z} ≃ {f : Perm V // Allowed src dst f} where
  toFun z := ⟨perm src dst z.val z.property,perm_allowed src dst z.val z.property⟩
  invFun f := ⟨selection src dst f.val,selection_cover src dst simple f.val f.property⟩
  left_inv z := Subtype.ext (selection_perm src dst simple z.val z.property)
  right_inv f := Subtype.ext (perm_selection src dst simple f.val f.property)

variable {R : Type*} [CommMonoid R] [Fintype V] [Fintype E]

theorem selection_weight (src dst : E → V) (z : E → Bool) (hz : Cover src dst z)
    (X : E → R) : (∏ e, if z e then X e else 1)=∏ v, X (chosen src dst z hz v) := by
  classical
  rw [← Finset.prod_fiberwise (Finset.univ : Finset E) src]
  apply Finset.prod_congr rfl
  intro v _
  rw [Finset.prod_eq_single (chosen src dst z hz v)]
  · simp [(chosen_spec src dst z hz v).2]
  · intro e he hne
    have hs : src e=v := (Finset.mem_filter.mp he).2
    have hz' : z e≠true := fun hh => hne (chosen_unique src dst z hz v e ⟨hs,hh⟩)
    simp [hz']
  · intro hn
    exact False.elim (hn (by simp [(chosen_spec src dst z hz v).1]))

#print axioms next_bijective
#print axioms selection_cover
#print axioms coverEquiv
#print axioms selection_weight

end Paper7.MatchingPermutation
