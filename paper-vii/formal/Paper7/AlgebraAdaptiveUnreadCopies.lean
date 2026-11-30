import Paper7.AlgebraDependentCopyChoice

/-! Representatives from the actual, possibly unequal, unread-copy fibres.
The averaging space is the dependent product of the surviving fibres. -/
namespace Paper7.AdaptiveUnreadCopies
open Finset MainAverage
open scoped Classical BigOperators
variable {E Q : Type} [Fintype E] [DecidableEq E] [Fintype Q] {K : ℕ}

abbrev Edges (S : Finset (E×Fin K)) := {e : E // e ∈ S.image Prod.fst}
abbrev Fiber (S : Finset (E×Fin K)) (e : Edges S) := {j : Fin K // (e.val,j) ∈ S}

instance fiber_nonempty (S : Finset (E×Fin K)) (e : Edges S) : Nonempty (Fiber S e) := by
  obtain ⟨p,hp,he⟩ := mem_image.mp e.property
  change p.1=e.val at he
  exact ⟨⟨p.2,by simpa only [←he,Prod.mk.eta] using hp⟩⟩

def flatten (S : Finset (E×Fin K)) : (Σ e : Edges S, Fiber S e) ≃ S where
  toFun p := ⟨(p.1.val,p.2.val),p.2.property⟩
  invFun p := ⟨⟨p.val.1,mem_image.mpr ⟨p.val,p.property,rfl⟩⟩,⟨p.val.2,p.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def colour (S : Finset (E×Fin K)) (c : Q → E×Fin K → Bool)
    (q : Q×Bool) (e : Edges S) (j : Fiber S e) : Bool := decide (c q.1 (e.val,j.val)=q.2)

omit [Fintype E] [Fintype Q] in
theorem population (S : Finset (E×Fin K)) (c : Q → E×Fin K → Bool) (q : Q×Bool) :
    DependentCopies.population (Fiber S) (colour S c) q =
      ((S.filter (fun p => c q.1 p=q.2)).card : ℚ) := by
  have bit (v : Bool) : ((decide (v=q.2)).toNat:ℚ)=indicator (v=q.2) := by
    by_cases h : v=q.2 <;> simp [h,indicator]
  unfold DependentCopies.population colour
  simp_rw [bit]
  rw [←Fintype.sum_sigma']
  have transport := (flatten S).sum_comp (fun p : S => indicator (c q.1 p.val=q.2))
  change (∑p : (Σ e : Edges S,Fiber S e),indicator (c q.1 (p.1.val,p.2.val)=q.2)) = _ at transport
  rw [transport]
  have coe : (∑i : S,indicator (c q.1 i.val=q.2)) =
      ∑p∈S,indicator (c q.1 p=q.2) :=
    Finset.sum_coe_sort S (fun p : E×Fin K => indicator (c q.1 p=q.2))
  rw [coe]
  simp [indicator]

omit [Fintype E] [Fintype Q] in
theorem count (S : Finset (E×Fin K)) (c : Q → E×Fin K → Bool)
    (q : Q×Bool) (x : (e : Edges S) → Fiber S e) :
    DependentCopies.count (Fiber S) (colour S c) q x =
      (Fintype.card {e : Edges S // c q.1 (e.val,(x e).val)=q.2} : ℚ) := by
  have bit (v : Bool) : ((decide (v=q.2)).toNat:ℚ)=indicator (v=q.2) := by
    by_cases h : v=q.2 <;> simp [h,indicator]
  unfold DependentCopies.count colour
  simp_rw [bit]
  exact sum_indicator_card _

theorem balanced (S : Finset (E×Fin K)) (positive : 0 < K)
    (c : Q → E×Fin K → Bool)
    (mass : ∀ q b, (9:ℚ)*Fintype.card E*K/100 ≤ (S.filter (fun p => c q p=b)).card)
    (room : 5000*Fintype.card Q ≤ Fintype.card E) :
    ∃ x : (e : Edges S) → Fin K,
      (∀ e, (e.val,x e) ∈ S) ∧
      ∀ q b, (2:ℚ)*Fintype.card E/25 ≤
        Fintype.card {e : Edges S // c q (e.val,x e)=b} := by
  have capacity (e : Edges S) : Fintype.card (Fiber S e) ≤ K := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun j : Fin K => (e.val,j) ∈ S)
  have ambient : Fintype.card (Edges S) ≤ Fintype.card E :=
    Fintype.card_subtype_le _
  have margins (q : Q×Bool) : (9:ℚ)*Fintype.card E*K/100 ≤
      DependentCopies.population (Fiber S) (colour S c) q := by
    rw [population]
    exact mass q.1 q.2
  have enough : 2500*Fintype.card (Q×Bool) ≤ Fintype.card E := by
    simpa [Fintype.card_prod, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using room
  obtain ⟨x,hx⟩ := DependentCopies.balanced (Fiber S) K (Fintype.card E)
    positive capacity ambient (colour S c) margins enough
  refine ⟨fun e => (x e).val,fun e => (x e).property,fun q b => ?_⟩
  simpa only [count] using hx (q,b)

#print axioms flatten
#print axioms population
#print axioms count
#print axioms balanced
end Paper7.AdaptiveUnreadCopies
