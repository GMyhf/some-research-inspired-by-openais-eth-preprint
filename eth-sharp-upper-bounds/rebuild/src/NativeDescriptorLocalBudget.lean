import NativeDescriptorGroupOrder

namespace SharpETH.Compact.NativeDescriptorMonomials
open Paper7 NativeIncidenceEnvelope

theorem scope_card_le_terms {n : Nat} (ts : List (Finset (Fin n))) :
    (scope ts).card≤(ts.map Finset.card).sum := by
  have h (ts : List (Finset (Fin n))) (S : Finset (Fin n)) :
      (ts.foldl (·∪·) S).card≤S.card+(ts.map Finset.card).sum := by
    induction ts generalizing S with
    | nil => simp
    | cons t ts ih =>
      change (ts.foldl (·∪·) (S∪t)).card≤S.card+(t.card+(ts.map Finset.card).sum)
      exact (ih (S∪t)).trans
        (by simpa only [Nat.add_assoc] using Nat.add_le_add_right (Finset.card_union_le S t) (ts.map Finset.card).sum)
  simpa [scope] using h ts ∅

theorem support_card_polylog {n : Nat} (ts : List (Finset (Fin n))) (k : Nat)
    (cap : ∀ t∈ts,t.card≤k) : (scope ts).card≤ts.length*k := by
  apply (scope_card_le_terms ts).trans
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have a := cap t (by simp)
    have b := ih (fun z hz=>cap z (by simp [hz]))
    simpa [Nat.succ_mul,Nat.add_comm k] using Nat.add_le_add a b

theorem derived_test_selector_budget (a : Member) (k : Nat)
    (hd : ∀ t∈a.payload.row.ts,t.card≤k) :
    (NativePhysicalSlots.slots a.item.flags).length≤a.payload.row.ts.length*k := by
  have eq := picked_size a.payload (group_order_certificate a.b a.i a.inside)
  change (NativePhysicalSlots.slots a.payload.flags).length≤_
  rw [← eq]
  have h := NativeBalancedBlock.mask_card (scope a.payload.row.ts)
  rw [NativeHighTerm.mask,List.ofFn_eq_map,List.countP_map,List.countP_eq_length_filter] at h
  change (keepScope a.payload.row).slots.length=(scope a.payload.row.ts).card at h
  rw [h]
  exact support_card_polylog _ k hd

theorem selected_local_budget (a : Member) (k : Nat)
    (hd : ∀ t∈a.payload.row.ts,t.card≤k)
    (data : Fin a.payload.group.length→Bool) :
    (NativeTestProjection.Query.mk a.payload.group.length data a.item).support.card≤
      a.payload.row.ts.length*k := by
  let T := (NativeTestProjection.Query.mk a.payload.group.length data a.item).support
  have H : T.card≤(NativePhysicalSlots.slots a.item.flags).length := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ T
  exact H.trans (derived_test_selector_budget a k hd)

#print axioms selected_local_budget
#print axioms scope_card_le_terms
#print axioms support_card_polylog
#print axioms derived_test_selector_budget
end SharpETH.Compact.NativeDescriptorMonomials


