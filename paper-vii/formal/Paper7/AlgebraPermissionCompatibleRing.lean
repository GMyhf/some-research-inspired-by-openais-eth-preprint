import Paper7.AlgebraPermissionReservedForest
import Paper7.AlgebraPermissionRepairSwitch

/-! An actual common Hamiltonian connector arrangement for the repaired
six-vertex blocks and all compulsory secret-tour arcs on the branch. -/

namespace Paper7.PermissionCompatibleRing

open Finset Equiv PermissionSecretTour PermissionPureVertices PermissionRepairVertices
  PermissionReservedForest CycleCompletion
open scoped Classical BigOperators

variable {N : ℕ} {B : Type} [Fintype B] [DecidableEq B]
  (z : Spanning (Fin N)) (F C : Finset (Arc (Fin N))) (p:B×Fin 6↪Fin N)

omit [DecidableEq B] in
theorem exists_ring (large : 40≤N) (small : beta*(reserved z (bad F C)).card≤9*N)
    (number : Fintype.card B≤N/20) (away : ∀t,p t∉reserved z (bad F C))
    (forbid : ∀e∈F,¬hit z e) (compel : ∀e∈C,hit z e)
    (inner : ∀ b i q, ¬banned F (p (b,Fin.castSucc i)) (p (b,PermissionRepairSwitch.dest i q))) :
    ∃ T : SixSwitch.Blocks B (Fin N), T.port=p ∧
      (∀ u w, PermissionRepairSwitch.edge T u w → ¬banned F u w) ∧
      (∀ e∈C, ∀sign:B→Bool→Bool, PermissionRepairSwitch.enabled T sign e.val.1 e.val.2) := by
  let H := bad F C
  let R := reserved z H
  let J := places z H p
  let g := next z p
  have sub : H⊆R := fun _ h=>mem_union_left _ (mem_union_left _ h)
  have Hsmall := (Nat.mul_le_mul_left beta (card_le_card sub)).trans small
  have room : J.card+8*(N/beta)+1<Fintype.card (Fin N) := by
    have total := amount z H p
    change J.card≤2*H.card+5*Fintype.card B at total
    rw [Fintype.card_fin]
    unfold beta at *;omega
  have supply : R.card<(univ:Finset (Fin N)).card := by
    change beta*R.card≤9*N at small
    rw [card_univ,Fintype.card_fin];unfold beta at small;omega
  obtain ⟨origin,_,fresh⟩ := exists_mem_notMem_of_card_lt_card supply
  have pure_degree (x:Fin N) (h:x∉H) : degree F x≤N/beta := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<beta)).mpr
    rw [Nat.mul_comm]
    have no : x∉heavy F := fun e=>h (mem_union_right _ e)
    simp only [heavy,mem_filter,mem_univ,true_and,not_lt,Fintype.card_fin] at no
    exact no
  have row (x:Fin N) (hx:x∉J) : degree F x≤N/beta :=
    pure_degree x (fun h=>hx (mem_union_left _ ((near z H _).mpr (Or.inl h))))
  have col (x:Fin N) (hx:x∉J.image g) : degree F x≤N/beta :=
    pure_degree x (fun h=>hx (fixed_heads z H p away x h))
  obtain ⟨f,forced,clear⟩ := PermissionForestRing.complete F (N/beta) J g
    (Function.Embedding.refl _) (Function.Embedding.refl _) (index z p origin)
    (forest_inj z H p away) (ascending z H p away origin fresh) row col room
  have at_step (b:B) (i:Fin 5) : f.val (p (b,i.castSucc))=p (b,i.succ) :=
    (forced (left p (b,i)) (mem_union_right _ (mem_map.mpr ⟨(b,i),mem_univ _,rfl⟩))).trans (left_next z p _)
  let T : SixSwitch.Blocks B (Fin N) := ⟨p,f.val,at_step,f.property⟩
  have same (x:Fin N) (hx:x∈tails z H) : T.tour x=z.val x :=
    (forced x (mem_union_left _ hx)).trans (saved z H p away x hx)
  have disjoint_ (x:Fin N) (hx:x∈R) : SixSwitch.Other T x :=
    fun b i e=>away (b,i.castSucc) ((show x=p (b,i.castSucc) from e) ▸ hx)
  refine ⟨T,rfl,?_,?_⟩
  · intro u w allowed
    by_cases other : SixSwitch.Other T u
    · have dest := allowed.2 other
      by_cases h:u∈tails z H
      · intro ⟨e,he,eq⟩
        apply forbid e he
        change z.val e.val.1=e.val.2
        rw [eq]
        exact (same u h).symm.trans dest.symm
      · have free : u∉J := by
          intro hi
          rcases mem_union.mp hi with hi|hi
          · exact h hi
          · obtain ⟨⟨b,i⟩,_,rfl⟩ := mem_map.mp hi
            exact other b i rfl
        rw [dest]
        exact clear u free
    · simp only [SixSwitch.Other,not_forall,not_not] at other
      obtain ⟨b,i,rfl⟩ := other
      rcases allowed.1 b i rfl with eq|eq
      · rw [eq];exact inner b i false
      · rw [eq];exact inner b i true
  · intro e he sign
    have belong : e.val.1∈H := mem_union_left _ (mem_biUnion.mpr ⟨e,he,by simp⟩)
    have tmem : e.val.1∈tails z H := (near z H _).mpr (Or.inl belong)
    have other := disjoint_ _ (sub belong)
    have out : T.tour e.val.1=e.val.2 := (same _ tmem).trans (compel e he)
    exact ⟨⟨fun b i h=>(other b i h).elim,fun _=>out.symm⟩,
      fun b q h _=>(other b (PermissionRepairSwitch.tail q) h).elim⟩

#print axioms exists_ring
end Paper7.PermissionCompatibleRing
