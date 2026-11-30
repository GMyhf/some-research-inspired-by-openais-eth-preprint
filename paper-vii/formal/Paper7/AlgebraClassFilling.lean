import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

/-! The source's odd-class pairing and subsequent same-class padding
with actual fresh one-variable positive clauses. Each new component
has two old rows and one common subdivision column. -/

namespace Paper7.SourceFilling

open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {W C:Type} [Fintype W] [Fintype C] [DecidableEq W] [DecidableEq C]

abbrev OddRows (L:W→C→ℕ) (c:C) := {r:W // Odd (L r c)}

omit [Fintype C] [DecidableEq W] [DecidableEq C] in
theorem odd_count (L:W→C→ℕ) (c:C) (h:Even (∑r,L r c)) : Even (Fintype.card (OddRows L c)) := by
  rw [Fintype.card_subtype]
  exact (even_sum_iff_even_card_odd (fun r=>L r c)).mp h

abbrev Pairs (L:W→C→ℕ) (c:C) := Fin (Fintype.card (OddRows L c)/2)

noncomputable def pairRows (L:W→C→ℕ) (c:C) (h:Even (∑r,L r c)) : (Pairs L c×Bool) ≃ OddRows L c :=
  Fintype.equivOfCardEq (by
    obtain ⟨k,hk⟩:=odd_count L c h
    simp only [Pairs,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool];omega)

def adjust (n:ℕ) := n+if Odd n then 1 else 0

theorem adjust_even (n:ℕ) : Even (adjust n) := by
  by_cases h:Odd n
  · rw [adjust,if_pos h];obtain ⟨k,hk⟩:=h;exact ⟨k+1,by omega⟩
  · simpa only [adjust,if_neg h,add_zero] using Nat.not_odd_iff_even.mp h

def halfFill (H:ℕ) (n:ℕ) := (H-adjust n)/2

abbrev New (L:W→C→ℕ) (H:ℕ) :=
  ((c:C) × Pairs L c) ⊕ ((c:C) × (r:W) × Fin (halfFill H (L r c)))

def newCol (L:W→C→ℕ) (H:ℕ) : New L H→C:=Sum.elim Sigma.fst Sigma.fst

noncomputable def newRow (L:W→C→ℕ) (ev:∀c,Even (∑r,L r c)) (H:ℕ) : New L H→Bool→W :=
  Sum.elim (fun k b=>(pairRows L k.1 (ev k.1) (k.2,b)).val) (fun k _=>k.2.1)

def load {I:Type} [Fintype I] (v:I→W) (q:I→C) (r:W) (c:C) :=
  Fintype.card {i:I // v i=r ∧ q i=c}

omit [Fintype W] [Fintype C] in
theorem load_sum {I:Type} [Fintype I] (v:I→W) (q:I→C) (r:W) (c:C) :
    load v q r c=∑i:I,if v i=r ∧ q i=c then 1 else 0 := by
  simp [load,Fintype.card_subtype,Finset.sum_boole]

theorem generated (L:W→C→ℕ) (ev:∀c,Even (∑r,L r c)) (H:ℕ) (r:W) (c:C) :
    load (fun e:New L H×Bool=>newRow L ev H e.1 e.2) (fun e=>newCol L H e.1) r c=
      (if Odd (L r c) then 1 else 0)+2*halfFill H (L r c) := by
  classical
  rw [load_sum,Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp only [newRow,newCol,Sum.elim_inl,Sum.elim_inr,Fintype.sum_sigma]
  congr 1
  · rw [sum_eq_single c]
    · simp only [and_true]
      let v (e:Pairs L c×Bool) := if (pairRows L c (ev c) e).val=r then (1:ℕ) else 0
      change (∑i,∑b,v (i,b))=_
      rw [←Fintype.sum_prod_type v,←(pairRows L c (ev c)).symm.sum_comp v]
      simp only [v,Equiv.apply_symm_apply]
      by_cases h:Odd (L r c)
      · rw [if_pos h,sum_eq_single (⟨r,h⟩:OddRows L c)]
        · simp
        · intro i _ hi;rw [if_neg (fun e=>hi (Subtype.ext e))]
        · simp
      · rw [if_neg h];apply sum_eq_zero;intro i _;have ne : i.val≠r := fun e=>h (by rw [←e];exact i.property)
        exact if_neg ne
    · intro k _ hk;simp [hk]
    · simp
  · rw [sum_eq_single c]
    · simp only [and_true]
      rw [sum_eq_single r]
      · simp;omega
      · intro q _ hq;simp [hq]
      · simp
    · intro k _ hk;simp [hk]
    · simp

theorem filled (L:W→C→ℕ) (ev:∀c,Even (∑r,L r c)) {H:ℕ} (even:Even H)
    (room:∀r c,adjust (L r c)≤H) (r:W) (c:C) :
    L r c+load (fun e:New L H×Bool=>newRow L ev H e.1 e.2) (fun e=>newCol L H e.1) r c=H := by
  rw [generated,←Nat.add_assoc,←adjust,halfFill]
  obtain ⟨k,hk⟩:=adjust_even (L r c);obtain ⟨j,hj⟩:=even;have:=room r c;omega

theorem surplus {H n:ℕ} (small:16*n<H) (hH:4∣H) : H/4<halfFill H n := by
  unfold halfFill adjust
  obtain ⟨k,hk⟩:=hH
  split <;> rename_i ho
  · obtain ⟨j,hj⟩:=ho;omega
  · omega

#print axioms pairRows
#print axioms generated
#print axioms filled
#print axioms surplus

end Paper7.SourceFilling
