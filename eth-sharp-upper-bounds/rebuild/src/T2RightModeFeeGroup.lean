import NativeModeABI
import NativeModeBucketCapacityBridge

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open NativeSourceCount (Incidence actual_slot_incidence_capacity)
open Menu (Base Slot leftOwner rightOwner sAt indices)
open NativeBalancedBlock (Block block_size block_owner)
open NativeIncidenceEnvelope (Query scope scope_mem)
open scoped BigOperators

private def chosenSlots (a : Base) (s : Bool) (g : Fin a.J) : Finset (Slot a) :=
  Finset.univ.filter (fun q => endpoint s q = g)

def actualGroupIncidenceSet (a : Base) (s : Bool) (g : Fin a.J) : Finset (Incidence a.q) :=
  Finset.univ.filter (fun e => endpoint s (leftOwner a e.val.1,rightOwner a e.val.2)=g)

/-- The physical group width is exactly the number of original live
incidences owned by that group: no duplicate locators or zero-width
rank cases alter the cardinality. -/
theorem actual_group_width_source_card (m : Mode) (s : Bool) (g : Fin m.a.J)
    (x : Menu.Wires m.a m.d → Bool) :
    (m.group s g x).totalWidth = (actualGroupIncidenceSet m.a s g).card := by
  classical
  rw [group_total_width, total_original_slots]
  have nd : (indices m.a).Nodup := (List.nodup_finRange _).product (List.nodup_finRange _)
  have nd' : (m.groupList s g).Nodup := nd.filter _
  have all : (m.groupList s g).toFinset = chosenSlots m.a s g := by
    ext q
    have inc : q ∈ indices m.a :=
      List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩
    simp [Mode.groupList,groupIndices,chosenSlots,inc]
  rw [← List.sum_toFinset (fun q => (sAt m.a m.d q).b.Ngh) nd',all]
  simp_rw [actual_slot_incidence_capacity]
  let pairOwner := fun e : Incidence m.a.q => (leftOwner m.a e.val.1,rightOwner m.a e.val.2)
  have h := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Incidence m.a.q))
    (chosenSlots m.a s g) pairOwner
  simpa [blockSupport, pairOwner,actualGroupIncidenceSet,chosenSlots] using h

private theorem grouped_card_le {α β : Type} [DecidableEq β] [Fintype α]
    (f : α → β) (B : Finset β) (D : Nat)
    (h : ∀ j : β, ((Finset.univ : Finset α).filter (fun e=>f e=j)).card ≤ D) :
    ((Finset.univ : Finset α).filter (fun e=>f e∈B)).card ≤ B.card*D := by
  rw [← Finset.sum_card_fiberwise_eq_card_filter _ B f]
  exact (Finset.sum_le_sum (fun j _=>h j)).trans_eq (by simp)

private theorem row_fibre_card (q : Query) (i : Fin q.rows.length) :
    ((Finset.univ : Finset (Incidence q)).filter (fun e=>e.val.1=i)).card =
      (scope (q.rows.get i)).card := by
  classical
  let f : {e : Incidence q // e.val.1=i} ≃ {v : Fin q.n // v ∈ scope (q.rows.get i)} :=
    { toFun := fun e=> ⟨e.val.val.2, by
        have hp := e.val.property
        change (∃ t∈q.rows.get e.val.val.1, e.val.val.2∈t) at hp
        rw [e.property] at hp
        exact (scope_mem ..).mpr hp⟩
      invFun := fun v=> ⟨⟨(i,v.val),(scope_mem ..).mp v.property⟩,rfl⟩
      left_inv := fun e => by
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext e.property.symm rfl
      right_inv := fun _=>rfl }
  have H := Fintype.card_congr f
  rw [Fintype.card_subtype, Fintype.card_subtype] at H
  have eq : (Finset.univ : Finset (Fin q.n)).filter (fun v=>v ∈ scope (q.rows.get i)) = scope (q.rows.get i) := by
    ext v
    simp
  rw [eq] at H
  exact H

private theorem col_fibre_card (q : Query) (v : Fin q.n) :
    ((Finset.univ : Finset (Incidence q)).filter (fun e=>e.val.2=v)).card =
      (q.rows.filter (fun r=>decide (v ∈ scope r))).length := by
  classical
  let f : {e : Incidence q // e.val.2=v} ≃ {i : Fin q.rows.length // v ∈ scope (q.rows.get i)} :=
    { toFun := fun e=> ⟨e.val.val.1, by
        have hp := e.val.property
        change (∃ t∈q.rows.get e.val.val.1, e.val.val.2∈t) at hp
        rw [e.property] at hp
        exact (scope_mem ..).mpr hp⟩
      invFun := fun i=> ⟨⟨(i.val,v),(scope_mem ..).mp i.property⟩,rfl⟩
      left_inv := fun e => by
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext rfl e.property.symm
      right_inv := fun _=>rfl }
  let xs := (List.finRange q.rows.length).filter (fun i=>decide (v ∈ scope (q.rows.get i)))
  have sx : xs.toFinset = (Finset.univ : Finset (Fin q.rows.length)).filter
      (fun i=>v ∈ scope (q.rows.get i)) := by
    ext i
    simp [xs]
  have H := Fintype.card_congr f
  rw [Fintype.card_subtype, Fintype.card_subtype, ← sx,
    List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)] at H
  change _ = xs.length at H
  conv_rhs => rw [← List.finRange_map_get q.rows,List.filter_map,List.length_map]
  exact H

private theorem block_card_le (b : Block) : b.set.card ≤ b.b := by
  rw [block_size]
  unfold Block.hi Block.lo
  by_cases h : b.h*b.b ≤ b.n
  · rw [min_eq_right h]
    calc
      min b.n ((b.h+1)*b.b) - b.h*b.b ≤ (b.h+1)*b.b - b.h*b.b :=
        Nat.sub_le_sub_right (min_le_right _ _) _
      _ = b.b := by rw [Nat.add_mul,Nat.one_mul]; omega
  · rw [min_eq_left (show b.n ≤ b.h*b.b by omega)]
    rw [Nat.sub_eq_zero_of_le (min_le_left ..)]
    exact Nat.zero_le _

/-- True left-group arity bounds use the physical balanced row block
and original row scope. -/
theorem actual_left_width_by_row_degree (m : Mode) (g : Fin m.a.J) (D : Nat)
    (h : ∀ i : Fin m.a.q.rows.length, (scope (m.a.q.rows.get i)).card ≤ D) :
    (m.group false g (fun _ => false)).totalWidth ≤
      (leftSourceBucket ⟨m,g⟩).rowsBlock.b*D := by
  let b := (leftSourceBucket ⟨m,g⟩).rowsBlock
  have s : actualGroupIncidenceSet m.a false g =
      (Finset.univ : Finset (Incidence m.a.q)).filter (fun e=>e.val.1 ∈ b.set) := by
    ext e
    simp only [actualGroupIncidenceSet, Finset.mem_filter,Finset.mem_univ,true_and]
    apply Iff.symm
    exact (block_owner b e.val.1).trans (Fin.ext_iff ..).symm
  rw [actual_group_width_source_card,s]
  apply (grouped_card_le (fun e : Incidence m.a.q=>e.val.1) b.set D
      (fun i=>(row_fibre_card m.a.q i).trans_le (h i))).trans
  exact Nat.mul_le_mul_right _ (block_card_le b)

/-- True right-group arity bounds use the physical balanced variable
block and the source count of residual rows touching a variable. -/
theorem actual_right_width_by_col_degree (m : Mode) (g : Fin m.a.J) (D : Nat)
    (h : ∀ v : Fin m.a.q.n, (m.a.q.rows.filter (fun r=>decide (v∈scope r))).length ≤ D) :
    (m.group true g (fun _ => false)).totalWidth ≤
      (rightSourceBucket ⟨m,g⟩).varsBlock.b*D := by
  let b := (rightSourceBucket ⟨m,g⟩).varsBlock
  have s : actualGroupIncidenceSet m.a true g =
      (Finset.univ : Finset (Incidence m.a.q)).filter (fun e=>e.val.2 ∈ b.set) := by
    ext e
    simp only [actualGroupIncidenceSet, Finset.mem_filter,Finset.mem_univ,true_and]
    apply Iff.symm
    exact (block_owner b e.val.2).trans (Fin.ext_iff ..).symm
  rw [actual_group_width_source_card,s]
  apply (grouped_card_le (fun e : Incidence m.a.q=>e.val.2) b.set D
      (fun v=>(col_fibre_card m.a.q v).trans_le (h v))).trans
  exact Nat.mul_le_mul_right _ (block_card_le b)

/-- The row-side degree advertised by the actual syntax cap is a
bound on the original balanced block used by the callback. -/
theorem actual_left_width_by_syntax (a : Environment) (g : Fin a.m.a.J) (k L : Nat)
    (syntaxBound : SourceSyntax a k L) :
    (a.m.group false g (fun _ => false)).totalWidth ≤
      (leftSourceBucket (a.inp g)).rowsBlock.b*(L*k) := by
  apply actual_left_width_by_row_degree
  intro i
  have h : a.m.a.q.rows.get i ∈ a.m.a.q.rows := List.get_mem ..
  exact (NativeDescriptorMonomials.support_card_polylog _ k (syntaxBound.2 _ h)).trans
    (Nat.mul_le_mul_right k (syntaxBound.1 _ h))

/-- Summing all measured slot capacities counts every live source incidence
exactly once. -/
theorem actual_total_slot_capacity (m : Mode) :
    (∑ q, (sAt m.a m.d q).b.Ngh) = Fintype.card (Incidence m.a.q) := by
  classical
  simp_rw [actual_slot_incidence_capacity]
  simpa only [blockSupport, Finset.mem_univ, Finset.filter_true, Finset.card_univ] using
    Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Incidence m.a.q))
      (Finset.univ : Finset (Slot m.a))
      (fun e => (leftOwner m.a e.val.1,rightOwner m.a e.val.2))

/-- The total incidence budget used in the physical sharp fee comes from the
actual source scan. It is bounded by rows times the proved per-row cap. -/
theorem actual_total_slot_capacity_by_syntax (a : Environment) (k L : Nat)
    (syntaxBound : SourceSyntax a k L) :
    (∑ q, (sAt a.m.a a.m.d q).b.Ngh) ≤ a.m.a.q.rows.length*(L*k) := by
  classical
  rw [actual_total_slot_capacity]
  have h (i : Fin a.m.a.q.rows.length) :
      (scope (a.m.a.q.rows.get i)).card ≤ L*k := by
    have hi : a.m.a.q.rows.get i ∈ a.m.a.q.rows := List.get_mem ..
    exact (NativeDescriptorMonomials.support_card_polylog _ k (syntaxBound.2 _ hi)).trans
      (Nat.mul_le_mul_right k (syntaxBound.1 _ hi))
  simpa only [Finset.mem_univ,Finset.filter_true,Finset.card_univ,Fintype.card_fin] using
    grouped_card_le (fun e : Incidence a.m.a.q => e.val.1) Finset.univ (L*k)
       (fun i => (row_fibre_card a.m.a.q i).trans_le (h i))

#print axioms actual_total_slot_capacity
#print axioms actual_total_slot_capacity_by_syntax

#print axioms actual_left_width_by_syntax

#print axioms actual_group_width_source_card
#print axioms actual_left_width_by_row_degree
#print axioms actual_right_width_by_col_degree
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
