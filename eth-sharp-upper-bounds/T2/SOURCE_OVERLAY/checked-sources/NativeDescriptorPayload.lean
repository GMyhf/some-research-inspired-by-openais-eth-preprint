import NativeDescriptorSelector
import NativeDescriptorRow

namespace SharpETH.Compact.NativeDescriptorMonomials
open Paper7 NativeDfsControl.Files
open NativeBucket.Width.RawMenu (Job)
open NativeIncidenceEnvelope

/-- The allocated vertex sees the shared whole group's physical endpoints.
    The test row itself remains on the original live variable domain. -/
structure Payload where
  i : Nat
  group : List (Nat × Nat)
  row : Row

def Payload.flagJob (p : Payload) : Job (selectorPlan false) :=
  ⟨p.i,p.group⟩

def Payload.raw (p : Payload) :=
  pair p.flagJob.src p.row.file

def Payload.out (p : Payload) :=
  pair (p.group.map (fun j=>decide (j.1=p.i)))
    (bank (keepScope p.row) p.row.ts)

theorem measured_payload : Computes Payload.raw Payload.out := by
  let r := copy Payload.raw
  exact (r.first.computes.then_ ((measured_flags false).reindex Payload.flagJob)).both
    (r.second.computes.then_ (measured_row.reindex Payload.row))

def Payload.flags (p : Payload) (j : Fin p.group.length) : Bool :=
  decide ((p.group.get j).1=p.i)

theorem flags_literal (p : Payload) :
    List.ofFn p.flags=p.group.map (fun e=>decide (e.1=p.i)) := by
  rw [List.ofFn_eq_map]
  change ((List.finRange p.group.length).map
    ((fun e : Nat × Nat=>decide (e.1=p.i)) ∘ p.group.get))=_
  rw [←List.map_map,List.finRange_map_get]

def Payload.picked (p : Payload) : List Nat :=
  (NativePhysicalSlots.slots p.flags).map (fun j=>(p.group.get j).2)

def Payload.order (p : Payload) : Prop :=
  p.picked=(keepScope p.row).slots.map Fin.val

theorem picked_size (p : Payload) (h : p.order) :
    (keepScope p.row).slots.length=(NativePhysicalSlots.slots p.flags).length := by
  have e := congrArg List.length h
  simpa only [Payload.picked,List.length_map] using e.symm

def transportTerms {n m : Nat} (h : n=m) (l : List (Finset (Fin n))) : List (Finset (Fin m)) :=
  h ▸ l

theorem transportBank {n m : Nat} (h : n=m) (l : List (Finset (Fin n))) :
    (MonomialScan.query (transportTerms h l) ∅).bank=(MonomialScan.query l ∅).bank := by
  cases h
  rfl

def Payload.item (p : Payload) (order : p.order) : NativeTestProjection.Item p.group.length :=
  ⟨p.flags,transportTerms (picked_size p order) (p.row.ts.map (keepScope p.row).compact)⟩

theorem native_projection_row (p : Payload) (order : p.order)
    (data : Fin p.group.length → Bool) :
    p.out=pair (List.ofFn (p.item order).flags)
      (NativeTestProjection.Query.mk p.group.length data (p.item order)).bank := by
  unfold Payload.out NativeTestProjection.Query.bank
  congr 1
  · exact (flags_literal p).symm
  · unfold bank
    change _=(MonomialScan.query (transportTerms (picked_size p order)
      (p.row.ts.map (keepScope p.row).compact)) ∅).bank
    rw [transportBank]

theorem measured_native_row :
    Computes (fun p : {p : Payload // p.order}=>p.val.raw)
      (fun p=>pair (List.ofFn (p.val.item p.property).flags)
        (NativeTestProjection.Query.mk p.val.group.length (fun _=>false) (p.val.item p.property)).bank) := by
  exact (measured_payload.reindex Subtype.val).congr
    (fun p=>native_projection_row p.val p.property (fun _=>false))

#print axioms measured_native_row

#print axioms native_projection_row
#print axioms picked_size
#print axioms measured_payload
end SharpETH.Compact.NativeDescriptorMonomials