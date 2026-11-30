import Paper7.AlgebraPermissionPathForest
import Paper7.AlgebraPermissionDiracForest
import Paper7.AlgebraSwitchRing

/-! The original four-vertex switches, reserved compulsory paths and unused
singletons admit one genuine Dirac connector order. -/
namespace Paper7.PermissionFourCompatible
open Finset Equiv PermissionSecretTour PermissionPureVertices PermissionRepairVertices
  PermissionPathForest CycleCompletion HCSwitch
open scoped Classical BigOperators
variable {N : ℕ} {B : Type} [Fintype B] [DecidableEq B]

omit [Fintype B] [DecidableEq B] in
theorem internal (S : HCSwitch.Blocks B (Fin N)) (u w : Fin N)
    (allowed : HCSwitch.edge S u w) (inside : ¬HCSwitch.Other S u) :
    ∃ b h, (u,w)=HCSwitch.directed S b h := by
  obtain ⟨b,hb⟩ := Classical.not_forall.mp inside
  have where_ : u=HCSwitch.v S b 0 ∨ u=HCSwitch.v S b 1 ∨ u=HCSwitch.v S b 2 := by
    by_contra! h
    exact hb h
  rcases where_ with rfl|rfl|rfl
  · rcases allowed.1 b rfl with rfl|rfl
    · exact ⟨b,(false,0),rfl⟩
    · exact ⟨b,(true,0),rfl⟩
  · rcases allowed.2.1 b rfl with rfl|rfl
    · exact ⟨b,(false,1),rfl⟩
    · exact ⟨b,(true,2),rfl⟩
  · rcases allowed.2.2.1 b rfl with rfl|rfl
    · exact ⟨b,(false,2),rfl⟩
    · exact ⟨b,(true,1),rfl⟩

omit [DecidableEq B] in
theorem exists_ring (z : Spanning (Fin N)) (F C : Finset (Arc (Fin N))) (p : B×Fin 4 ↪ Fin N)
    (large : 40 ≤ N) (small : beta*(reserved z (bad F C)).card ≤ 9*N)
    (number : Fintype.card B ≤ N/4) (away : ∀ t, p t ∉ reserved z (bad F C))
    (forbid : ∀ e∈F, ¬hit z e) (compel : ∀ e∈C, hit z e)
    (inner : ∀ b h, ¬banned F (p (b,(localArc h).1)) (p (b,(localArc h).2))) :
    ∃ T : HCSwitch.Blocks B (Fin N), T.port=p ∧
      (∀ u w, HCSwitch.edge T u w → ¬banned F u w) ∧
      (∀ e∈C, ∀ pick : B → Bool → Fin 3, ∀ sign : B → Bool → Bool,
        HCSwitch.enabled T pick sign e.val.1 e.val.2) := by
  let H := bad F C
  let R := reserved z H
  let J := places z H p
  let g := next z p
  have sub : H ⊆ R := fun _ h => mem_union_left _ (mem_union_left _ h)
  have Hsmall := (Nat.mul_le_mul_left beta (card_le_card sub)).trans small
  have room : J.card+max 3 (4*(N/beta)+2) ≤ Fintype.card (Fin N) := by
    have total := amount z H p
    change J.card ≤ 2*H.card+3*Fintype.card B at total
    rw [Fintype.card_fin]
    unfold beta at *
    omega
  have supply : R.card < (univ : Finset (Fin N)).card := by
    change beta*R.card ≤ 9*N at small
    rw [card_univ,Fintype.card_fin]
    unfold beta at small
    omega
  obtain ⟨origin,_,fresh⟩ := exists_mem_notMem_of_card_lt_card supply
  have pure_degree (x : Fin N) (h : x ∉ H) : degree F x ≤ N/beta := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < beta)).mpr
    rw [Nat.mul_comm]
    have no : x ∉ heavy F := fun e => h (mem_union_right _ e)
    simp only [heavy,mem_filter,mem_univ,true_and,not_lt,Fintype.card_fin] at no
    exact no
  have row (x : Fin N) (hx : x ∉ J) : degree F x ≤ N/beta :=
    pure_degree x (fun h => hx (mem_union_left _ ((near z H _).mpr (Or.inl h))))
  have col (x : Fin N) (hx : x ∉ J.image g) : degree F x ≤ N/beta :=
    pure_degree x (fun h => hx (fixed_heads z H p away x h))
  obtain ⟨f,forced,clear⟩ := PermissionDiracForest.complete F (N/beta) J g
    (Function.Embedding.refl _) (Function.Embedding.refl _) (index z p origin)
    (forest_inj z H p away) (ascending z H p away origin fresh) row col room
  have at_step (b : B) (i : Fin 3) : f.val (p (b,i.castSucc))=p (b,i.succ) :=
    (forced (left p (b,i)) (mem_union_right _ (mem_map.mpr ⟨(b,i),mem_univ _,rfl⟩))).trans (left_next z p _)
  let T : HCSwitch.Blocks B (Fin N) := ⟨p,f.val,at_step,f.property⟩
  have same (x : Fin N) (hx : x ∈ tails z H) : T.tour x=z.val x :=
    (forced x (mem_union_left _ hx)).trans (saved z H p away x hx)
  have disjoint_ (x : Fin N) (hx : x ∈ R) (b : B) (i : Fin 4) : x ≠ HCSwitch.v T b i :=
    fun eq => away (b,i) ((show x=p (b,i) from eq) ▸ hx)
  refine ⟨T,rfl,?_,?_⟩
  · intro u w allowed
    by_cases other : HCSwitch.Other T u
    · have dest := allowed.2.2.2 other
      by_cases h : u ∈ tails z H
      · intro ⟨e,he,eq⟩
        apply forbid e he
        change z.val e.val.1=e.val.2
        rw [eq]
        exact (same u h).symm.trans dest.symm
      · have free : u ∉ J := by
          intro hi
          rcases mem_union.mp hi with hi|hi
          · exact h hi
          · obtain ⟨⟨b,i⟩,_,rfl⟩ := mem_map.mp hi
            fin_cases i
            · exact (other b).1 rfl
            · exact (other b).2.1 rfl
            · exact (other b).2.2 rfl
        rw [dest]
        exact clear u free
    · obtain ⟨b,h,eq⟩ := internal T u w allowed other
      have fst := congrArg Prod.fst eq
      have snd := congrArg Prod.snd eq
      change u=p (b,(localArc h).1) at fst
      change w=p (b,(localArc h).2) at snd
      rw [fst,snd]
      exact inner b h
  · intro e he pick sign
    have belong : e.val.1 ∈ H := mem_union_left _ (mem_biUnion.mpr ⟨e,he,by simp⟩)
    have tmem : e.val.1 ∈ tails z H := (near z H _).mpr (Or.inl belong)
    have out : T.tour e.val.1=e.val.2 := (same _ tmem).trans (compel e he)
    have no := disjoint_ e.val.1 (sub belong)
    refine ⟨⟨fun b h => (no b 0 h).elim,fun b h => (no b 1 h).elim,
      fun b h => (no b 2 h).elim,fun _ => out.symm⟩,?_⟩
    intro b h eq
    exact (no b (localArc (h,pick b h)).1 (congrArg Prod.fst eq)).elim

#print axioms internal
#print axioms exists_ring
end Paper7.PermissionFourCompatible
