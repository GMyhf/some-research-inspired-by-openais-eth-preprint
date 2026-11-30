import Paper7.AlgebraTourMarginals
import Paper7.AlgebraPermissionArenaForest
import Paper7.AlgebraPermissionCoreSegment
import Paper7.AlgebraPermissionCompatibleRing

/-! Build the outer ring with a fixed contiguous arena before specifying
any of its internal arcs. All external connector and switch arcs avoid the
actual transcript's forbidden set. -/
namespace Paper7.PermissionArenaRing

open Finset Equiv PermissionSecretTour PermissionPureVertices PermissionRepairVertices
  PermissionReservedForest PermissionCoreSegment CycleCompletion
open scoped Classical BigOperators

variable {N:ℕ} {B:Type} [Fintype B] (z:Spanning (Fin N)) (F C:Finset (Arc (Fin N)))
  (p:B×Fin 6↪Fin N) (R:Finset (Fin N)) (a d:R)

theorem ring (large:10000≤N) (small:beta*(reserved z (bad F C)).card≤9*N)
    (number:Fintype.card B≤N/20) (size:R.card=N/1000) (ad:a≠d)
    (pure:∀v∈R,v∉reserved z (bad F C)) (away:∀t,p t∉reserved z (bad F C)∪R)
    (forbid:∀e∈F,¬hit z e) (compel:∀e∈C,hit z e)
    (inner:∀b i q,¬banned F (p (b,Fin.castSucc i)) (p (b,PermissionRepairSwitch.dest i q))) :
    ∃T:SixSwitch.Blocks B (Fin N),T.port=p ∧
      Nonempty (Segment (⟨T.tour,T.spanning⟩:Spanning (Fin N)) R a d) ∧
      (∀u w,¬internal R d u → PermissionRepairSwitch.edge T u w → ¬banned F u w) ∧
      (∀e∈C,∀sign:B→Bool→Bool,PermissionRepairSwitch.enabled T sign e.val.1 e.val.2) := by
  let H:=bad F C
  let U:=reserved z H
  let J:=places z H p
  let g:=PermissionReservedForest.next z p
  have ban(t:B×Fin 6):p t∉U:=fun h=>away t (mem_union_left _ h)
  have clear(t:B×Fin 6):p t∉R:=fun h=>away t (mem_union_right _ h)
  have sub:H⊆U:=fun _ h=>mem_union_left _ (mem_union_left _ h)
  have h0:beta*H.card≤9*N:=(Nat.mul_le_mul_left beta (card_le_card sub)).trans small
  have nR:2≤Fintype.card R:=by rw [Fintype.card_coe,size];omega
  obtain ⟨ref,close⟩:=TourMarginals.exists_arc nR d a ad.symm
  let Tails:=PermissionArenaForest.mask J R d
  let step:=PermissionArenaForest.next g R ref
  have off(x:Fin N)(h:x∈J):x∉R ∧ g x∉R:=by
    rcases mem_union.mp h with tail|edge
    · have pair:=protected_ z H x tail
      exact ⟨fun h=>pure x h pair.1,fun h=>pure (g x) h (by change PermissionReservedForest.next z p x∈U;rw [saved z H p ban x tail];exact pair.2)⟩
    · obtain ⟨t,_,rfl⟩:=mem_map.mp edge
      exact ⟨clear _,by change PermissionReservedForest.next z p (left p t)∉R;rw [left_next];exact clear (t.1,t.2.succ)⟩
  have hsize:=PermissionArenaForest.amount J R d
  have oldSize:=amount z H p
  have room:Tails.card+8*(N/beta)+1<Fintype.card (Fin N):=by
    change Tails.card≤J.card+R.card at hsize
    change J.card≤2*H.card+5*Fintype.card B at oldSize
    rw [Fintype.card_fin];unfold beta at *;omega
  have supply:U.card<(univ:Finset (Fin N)).card:=by
    change beta*U.card≤9*N at small
    rw [card_univ,Fintype.card_fin];unfold beta at small;omega
  obtain ⟨origin,_,fresh⟩:=exists_mem_notMem_of_card_lt_card supply
  have degree_ (x:Fin N) (h:x∉H):degree F x≤N/beta:=by
    apply (Nat.le_div_iff_mul_le (by decide : 0<beta)).mpr
    rw [Nat.mul_comm]
    have clean:x∉heavy F:=fun e=>h (mem_union_right _ e)
    simpa only [heavy,mem_filter,mem_univ,true_and,not_lt,Fintype.card_fin] using clean
  have row (x:Fin N) (hx:x∉Tails):degree F x≤N/beta:=degree_ x
    (fun h=>hx (mem_union_left _ (mem_union_left _ ((near z H x).mpr (Or.inl h)))))
  have cols (x:Fin N) (hx:x∉Tails.image step):degree F x≤N/beta:=degree_ x
    (fun h=>hx (PermissionArenaForest.covers J g R d ref off (fixed_heads z H p ban x h)))
  obtain ⟨tour,forced,safe⟩:=PermissionForestRing.complete F (N/beta) Tails step
    (Function.Embedding.refl _) (Function.Embedding.refl _)
    (PermissionArenaForest.index (index z p origin) R a ref)
    (PermissionArenaForest.injective J g R d ref off (forest_inj z H p ban))
    (PermissionArenaForest.ascending J g (index z p origin) R a d ref off (ascending z H p ban origin fresh) close)
    row cols room
  have old (x:Fin N) (h:x∈J):tour.val x=g x:=
    (forced x (mem_union_left _ h)).trans (PermissionArenaForest.saved J g R ref off x h)
  have at_step (b:B)(i:Fin 5):tour.val (p (b,i.castSucc))=p (b,i.succ):=
    (old (left p (b,i)) (mem_union_right _ (mem_map.mpr ⟨(b,i),mem_univ _,rfl⟩))).trans (left_next z p _)
  let S:SixSwitch.Blocks B (Fin N):=⟨p,tour.val,at_step,tour.property⟩
  have proper:R≠univ:=fun eq=>by rw [eq,card_univ,Fintype.card_fin] at size;omega
  have spine (x:R) (ne:x≠d):tour.val x.val=(ref.val x).val:=
    (forced x.val (mem_union_right _ (mem_erase.mpr ⟨fun e=>ne (Subtype.ext e),x.property⟩))).trans
      (PermissionArenaForest.spine g R ref x)
  have same (x:Fin N) (hx:x∈tails z H):S.tour x=z.val x:=(old x (mem_union_left _ hx)).trans (saved z H p ban x hx)
  have noBlock(x:Fin N)(hx:x∈U):SixSwitch.Other S x:=
    fun b i e=>ban (b,i.castSucc) ((show x=p (b,i.castSucc) from e) ▸ hx)
  refine ⟨S,rfl,⟨⟨ref,close,spine,proper⟩⟩,?_,?_⟩
  · intro x y zone enabled
    by_cases other:SixSwitch.Other S x
    · have dest:=enabled.2 other
      by_cases t:x∈tails z H
      · intro ⟨e,he,eq⟩
        apply forbid e he
        change z.val e.val.1=e.val.2
        rw [eq]
        exact (same x t).symm.trans dest.symm
      · have free:x∉Tails:=by
          intro inMask
          rcases mem_union.mp inMask with original|arena
          · rcases mem_union.mp original with h|h
            · exact t h
            · obtain ⟨⟨b,i⟩,_,rfl⟩:=mem_map.mp h
              exact other b i rfl
          · exact zone ⟨(mem_erase.mp arena).2,(mem_erase.mp arena).1⟩
        rw [dest]
        exact safe x free
    · simp only [SixSwitch.Other,not_forall,not_not] at other
      obtain ⟨b,i,rfl⟩:=other
      rcases enabled.1 b i rfl with h|h
      · rw [h];exact inner b i false
      · rw [h];exact inner b i true
  · intro e he sign
    have h:e.val.1∈H:=mem_union_left _ (mem_biUnion.mpr ⟨e,he,by simp⟩)
    have t:e.val.1∈tails z H:=(near z H _).mpr (Or.inl h)
    have o:=noBlock _ (sub h)
    have value:S.tour e.val.1=e.val.2:=(same _ t).trans (compel e he)
    exact ⟨⟨fun b i h=>(o b i h).elim,fun _=>value.symm⟩,fun b q h _=>(o b (PermissionRepairSwitch.tail q) h).elim⟩

#print axioms ring
end Paper7.PermissionArenaRing
