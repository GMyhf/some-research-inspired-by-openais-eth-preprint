import NativeDescriptorPayload
import NativeDescriptorBlockOrder
import NativeDescriptorMonotone

namespace SharpETH.Compact.NativeDescriptorMonomials
open NativeBucket
open NativeBalancedBlock
open NativeIncidenceEnvelope
open Paper7 NativeDfsControl.Files

def groupOrdered (a : NativeBucket.Job) : List (Nat × Fin a.q.n) :=
  (List.finRange a.J).flatMap (fun h => ({a with h:=h.val} : NativeBucket.Job).ordered)

theorem select_append {n : Nat} (i : Nat) (xs ys : List (Nat × Fin n)) :
    orderedRow i (xs++ys)=orderedRow i xs++orderedRow i ys := by
  simp [orderedRow]

theorem select_flatMap {n : Nat} {ι : Type} (i : Nat) (hs : List ι)
    (f : ι → List (Nat × Fin n)) :
    orderedRow i (hs.flatMap f)=hs.flatMap (fun h=>orderedRow i (f h)) := by
  induction hs with
  | nil => rfl
  | cons h hs ih => simp [List.flatMap_cons,select_append,ih]

theorem exact_group_order (a : NativeBucket.Job) (i : Fin a.q.rows.length)
    (hi : i∈a.rowsBlock.set) :
    orderedRow i.val (groupOrdered a) =
      (List.finRange a.q.n).filter (fun v=>decide (v∈scope (a.q.rows.get i))) := by
  unfold groupOrdered
  rw [select_flatMap]
  have R (h : Fin a.J) :
      orderedRow i.val ({a with h:=h.val} : NativeBucket.Job).ordered =
        (List.finRange a.q.n).filter (fun v=>
          decide (owner a.varsBlock v=h) && decide (v∈scope (a.q.rows.get i))) := by
    let b : NativeBucket.Job := {a with h:=h.val}
    have bi : i∈b.rowsBlock.set := hi
    change orderedRow i.val b.ordered = _
    rw [block_row b i bi]
    congr 1
    funext v
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.and_eq_true]
    rw [block_owner b.varsBlock v]
    constructor
    · rintro ⟨e,t⟩; exact ⟨Fin.ext e,t⟩
    · rintro ⟨e,t⟩; exact ⟨congrArg Fin.val e,t⟩
  simp only [R]
  apply monotone_buckets
  intro x y e
  exact Nat.div_le_div_right e

def groupPayload (a : NativeBucket.Job) (i : Fin a.q.rows.length) : Payload :=
  ⟨i.val,(groupOrdered a).map (fun e=>(e.1,e.2.val)),⟨a.q.n,a.q.rows.get i⟩⟩

theorem picked_filter (p : Payload) :
    p.picked=(p.group.filter (fun e=>decide (e.1=p.i))).map Prod.snd := by
  unfold Payload.picked NativePhysicalSlots.slots
  change ((List.finRange p.group.length).filter ((fun (e : Nat × Nat)=>decide (e.1=p.i)) ∘ p.group.get)).map
    (Prod.snd ∘ p.group.get)=_
  rw [← List.map_map,← List.filter_map,List.finRange_map_get]

theorem group_order_certificate (a : NativeBucket.Job) (i : Fin a.q.rows.length)
    (hi : i∈a.rowsBlock.set) : (groupPayload a i).order := by
  unfold Payload.order
  rw [picked_filter]
  rw [show ((groupPayload a i).group.filter (fun e=>decide (e.1=(groupPayload a i).i))).map Prod.snd =
      (orderedRow i.val (groupOrdered a)).map Fin.val from by
        simp [groupPayload,orderedRow,List.filter_map,List.map_map,Function.comp_def]]
  rw [exact_group_order a i hi]
  rfl

structure Member where
  b : NativeBucket.Job
  i : Fin b.q.rows.length
  inside : i ∈ b.rowsBlock.set

def Member.payload (a : Member) := groupPayload a.b a.i

def Member.item (a : Member) : NativeTestProjection.Item a.payload.group.length :=
  a.payload.item (group_order_certificate a.b a.i a.inside)

theorem measured_group_row :
    Computes (fun a : Member=>a.payload.raw)
      (fun a=>pair (List.ofFn a.item.flags)
        (NativeTestProjection.Query.mk a.payload.group.length (fun _=>false) a.item).bank) := by
  apply (measured_payload.reindex Member.payload).congr
  intro a
  exact native_projection_row a.payload
    (group_order_certificate a.b a.i a.inside) (fun _=>false)

#print axioms measured_group_row
#print axioms exact_group_order
#print axioms picked_filter
#print axioms group_order_certificate
end SharpETH.Compact.NativeDescriptorMonomials




