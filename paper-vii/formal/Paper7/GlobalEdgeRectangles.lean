import Paper7.GlobalEdgeLabels
import Paper7.AlgebraEuclideanCuts
import Mathlib.Data.Fintype.Card

/-! Positive covers may change the balanced vertex cut at every rectangle.
The bound counts actual consistent global edge labels in each member;
it is not a fixed-cut flattening bound. -/
namespace Paper7.GlobalEdge
open Finset
open scoped BigOperators Classical
variable {V E : Type} [Fintype E]
variable (p : E → Bool → V) (q : ℕ)

theorem crossing_fixed (c : V → Bool) (Q : Half (E:=E) q → Prop)
    (box : Rectangle p q c Q) (safe : ∀x,Q x→consistent q x)
    (σ τ : Global (E:=E) q) (hs : Q (diagonal q σ)) (ht : Q (diagonal q τ))
    (e : E) (crosses : e∈EuclideanCuts.boundary p c) : σ e=τ e := by
  have h := safe _ (box _ _ hs ht) e
  have different : c (p e false)≠c (p e true) := (mem_filter.mp crosses).2
  change (if c (p e false) then σ e else τ e)=(if c (p e true) then σ e else τ e) at h
  cases h₀ : c (p e false) <;> cases h₁ : c (p e true) <;> simp_all

noncomputable def accepted (Q : Half (E:=E) q → Prop) : Finset (Global (E:=E) q) :=
  univ.filter fun σ => Q (diagonal q σ)

theorem mem_accepted (Q : Half (E:=E) q → Prop) (σ : Global (E:=E) q) :
    σ∈accepted q Q ↔ Q (diagonal q σ) := by classical simp [accepted]

theorem rectangle_card (c : V → Bool) (Q : Half (E:=E) q → Prop)
    (box : Rectangle p q c Q) (safe : ∀x,Q x→consistent q x) :
    (accepted q Q).card ≤ q^(Fintype.card E-(EuclideanCuts.boundary p c).card) := by
  classical
  let outside := (EuclideanCuts.boundary p c)ᶜ
  let restrict (σ : accepted q Q) : outside → Fin q := fun e => σ.val e.val
  have inj : Function.Injective restrict := by
    intro σ τ eq
    apply Subtype.ext
    funext e
    by_cases h : e∈EuclideanCuts.boundary p c
    · exact crossing_fixed p q c Q box safe σ.val τ.val
        ((mem_accepted q Q _).mp σ.property) ((mem_accepted q Q _).mp τ.property) e h
    · exact congrFun eq ⟨e,mem_compl.mpr h⟩
  have h := Fintype.card_le_of_injective restrict inj
  simpa [outside,Fintype.card_fun] using h

noncomputable def nonemptyMembers {J : Type} [Fintype J]
    (Q : J → Half (E:=E) q → Prop) : Finset J :=
  univ.filter fun j => (accepted q (Q j)).Nonempty

theorem cover_card {J : Type} [Fintype J] (Q : J → Half (E:=E) q → Prop)
    (covers : ∀σ : Global (E:=E) q,∃j,Q j (diagonal q σ)) :
    q^Fintype.card E ≤ ∑j∈nonemptyMembers q Q,(accepted q (Q j)).card := by
  classical
  let pick (σ : Global (E:=E) q) : J := Classical.choose (covers σ)
  have belongs (σ : Global (E:=E) q) : σ∈accepted q (Q (pick σ)) :=
    (mem_accepted q _ _).mpr (Classical.choose_spec (covers σ))
  have active (σ : Global (E:=E) q) : pick σ∈nonemptyMembers q Q :=
    mem_filter.mpr ⟨mem_univ _,⟨σ,belongs σ⟩⟩
  let into (σ : Global (E:=E) q) : (j : nonemptyMembers q Q) × accepted q (Q j.val) :=
    ⟨⟨pick σ,active σ⟩,⟨σ,belongs σ⟩⟩
  have inj : Function.Injective into := by
    intro σ τ h
    exact congrArg (fun a : (j : nonemptyMembers q Q) × accepted q (Q j.val) => a.2.val) h
  have h := Fintype.card_le_of_injective into inj
  simp only [Fintype.card_sigma,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] at h
  exact h.trans_eq (Finset.sum_coe_sort (nonemptyMembers q Q) (fun j => (accepted q (Q j)).card))

theorem changing_cuts {J : Type} [Fintype J] (hq : 0<q) (b : ℕ)
    (c : J → V → Bool) (Q : J → Half (E:=E) q → Prop)
    (box : ∀j,Rectangle p q (c j) (Q j)) (safe : ∀j x,Q j x→consistent q x)
    (balanced : ∀j∈nonemptyMembers q Q,b≤(EuclideanCuts.boundary p (c j)).card)
    (covers : ∀σ : Global (E:=E) q,∃j,Q j (diagonal q σ)) :
    q^b ≤ (nonemptyMembers q Q).card := by
  classical
  obtain ⟨j,hj⟩ := covers (fun _ => ⟨0,hq⟩)
  have active : j∈nonemptyMembers q Q :=
    mem_filter.mpr ⟨mem_univ _,⟨_,(mem_accepted q _ _).mpr hj⟩⟩
  have bn : b≤Fintype.card E := (balanced j active).trans (card_le_univ _)
  have per (j) (hj : j∈nonemptyMembers q Q) :
      (accepted q (Q j)).card ≤ q^(Fintype.card E-b) := by
    apply (rectangle_card p q (c j) (Q j) (box j) (safe j)).trans
    apply Nat.pow_le_pow_right hq
    exact Nat.sub_le_sub_left (balanced j hj) _
  have total := (cover_card q Q covers).trans (sum_le_sum per)
  simp only [sum_const,nsmul_eq_mul] at total
  have exponent : q^Fintype.card E=q^b*q^(Fintype.card E-b) := by
    rw [←pow_add,Nat.add_sub_of_le bn]
  rw [exponent] at total
  exact Nat.le_of_mul_le_mul_right total (pow_pos hq _)

#print axioms crossing_fixed
#print axioms rectangle_card
#print axioms changing_cuts
end Paper7.GlobalEdge
