import Paper7.AlgebraAdaptiveUnreadCopies
import Paper7.AlgebraPairBias

/-! Extend the representative colours onto the actual pure arcs.
Arcs with no unread representative receive a fixed colour.  Every true
representative keeps its colour, so both lower colour masses survive. -/
namespace Paper7.AdaptiveUnreadCopies
open Finset MainAverage
open scoped Classical BigOperators
variable {E F Q : Type} [Fintype E] [DecidableEq E] [Fintype F] {K : ℕ}

def extend (S : Finset (E×Fin K)) (c : Q → E×Fin K → Bool)
    (x : (e : Edges S) → Fin K) (f : F ↪ E) (q : Q) (a : F) : Bool :=
  if h : f a ∈ S.image Prod.fst then c q (f a,x ⟨f a,h⟩) else false

omit [Fintype E] [Fintype F] in
theorem on_representative (S : Finset (E×Fin K)) (c : Q → E×Fin K → Bool)
    (x : (e : Edges S) → Fin K) (f : F ↪ E) (q : Q)
    (e : Edges S) (a : F) (eq : f a=e.val) :
    extend S c x f q a=c q (e.val,x e) := by
  have inside : f a ∈ S.image Prod.fst := eq ▸ e.property
  have same : (⟨f a,inside⟩ : Edges S)=e := Subtype.ext eq
  unfold extend
  rw [dif_pos inside,same,eq]

omit [Fintype E] in
theorem colour_count (S : Finset (E×Fin K)) (c : Q → E×Fin K → Bool)
    (x : (e : Edges S) → Fin K) (f : F ↪ E)
    (contained : ∀ e : Edges S, ∃ a, f a=e.val) (q : Q) (b : Bool) :
    Fintype.card {e : Edges S // c q (e.val,x e)=b} ≤
      Fintype.card {a : F // extend S c x f q a=b} := by
  let lift (e : Edges S) : F := Classical.choose (contained e)
  have back (e : Edges S) : f (lift e)=e.val := Classical.choose_spec (contained e)
  have inj : Function.Injective lift := by
    intro e d h
    exact Subtype.ext ((back e).symm.trans ((congrArg f h).trans (back d)))
  let embed (e : {e : Edges S // c q (e.val,x e)=b}) : {a : F // extend S c x f q a=b} :=
    ⟨lift e.val,(on_representative S c x f q e.val (lift e.val) (back e.val)).trans e.property⟩
  exact Fintype.card_le_of_injective embed (fun a b h => Subtype.ext (inj (congrArg Subtype.val h)))

theorem density (S : Finset (E×Fin K)) (c : Q → E×Fin K → Bool)
    (x : (e : Edges S) → Fin K) (f : F ↪ E)
    (contained : ∀ e : Edges S, ∃ a, f a=e.val) (positive : 0 < Fintype.card F)
    (q : Q) (mass : ∀ b, (2:ℚ)*Fintype.card E/25 ≤
      Fintype.card {e : Edges S // c q (e.val,x e)=b}) :
    (2:ℚ)/25 ≤ mean (PairBias.bit (extend S c x f q)) ∧
      mean (PairBias.bit (extend S c x f q)) ≤ (23:ℚ)/25 := by
  let C := extend S c x f q
  have ambient : (Fintype.card F:ℚ) ≤ Fintype.card E := by
    exact_mod_cast Fintype.card_le_of_injective f f.injective
  have low (b : Bool) : (2:ℚ)*Fintype.card F/25 ≤ Fintype.card {a : F // C a=b} := by
    have h : (Fintype.card {e : Edges S // c q (e.val,x e)=b}:ℚ) ≤
        Fintype.card {a : F // C a=b} := by
      exact_mod_cast colour_count S c x f contained q b
    have m := mass b
    linarith only [ambient,h,m]
  have partition : Fintype.card {a : F // C a=false}+Fintype.card {a : F // C a=true}=
      Fintype.card F := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv C)
    simpa only [Fintype.card_sigma,Fintype.sum_bool,add_comm] using h
  have partitionQ : (Fintype.card {a : F // C a=false}:ℚ)+Fintype.card {a : F // C a=true}=
      Fintype.card F := by exact_mod_cast partition
  have value : mean (PairBias.bit C) = Fintype.card {a : F // C a=true}/(Fintype.card F:ℚ) := by
    have bit : PairBias.bit C = fun a => indicator (C a=true) := by
      funext a
      cases h : C a <;> simp [PairBias.bit,indicator,h]
    rw [bit,mean,sum_indicator_card]
  have pos : (0:ℚ) < Fintype.card F := by exact_mod_cast positive
  change (2:ℚ)/25 ≤ mean (PairBias.bit C) ∧ mean (PairBias.bit C) ≤ (23:ℚ)/25
  rw [value]
  constructor
  · apply (le_div_iff₀ pos).mpr
    nlinarith only [low true]
  · apply (div_le_iff₀ pos).mpr
    nlinarith only [low false,partitionQ]

#print axioms on_representative
#print axioms colour_count
#print axioms density
end Paper7.AdaptiveUnreadCopies
