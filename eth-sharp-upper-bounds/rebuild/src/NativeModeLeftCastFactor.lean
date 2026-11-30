import NativeModeRowFactor
import NativeDescriptorGroupOrder

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeSourceCount
open Paper7 NativeDescriptorMonomials

def castSupport {n m : Nat} (h : n=m) (S : Finset (Fin n)) : Finset (Fin m) := h ▸ S

theorem keep_cast_member {n m : Nat} (h : n=m) (S : Finset (Fin m)) (j : Fin n) :
    j∈castSupport h.symm S ↔ Fin.cast h j∈S := by
  cases h
  rfl

theorem cast_row_difference {n m : Nat} (h : n=m) (terms : List (Finset (Fin n)))
    (S : Finset (Fin m)) (p d : Nat) :
    MainDifferences.diff S (fun T=>trackJet p d (monomialCount (transportTerms h terms) T : Int)) =
    MainDifferences.diff (castSupport h.symm S) (fun T=>trackJet p d (monomialCount terms T : Int)) := by
  cases h
  rfl

def rowProbe (m : Member) (w : Fin m.payload.group.length→Bool) : NativeTestProjection.Query :=
  ⟨m.payload.group.length,w,m.item⟩

def leftSourceSelected (m : Member) (w : Fin m.payload.group.length→Bool) :
    Finset (keepScope (row m.b.q m.i)).small :=
  castSupport (picked_size m.payload (group_order_certificate m.b m.i m.inside)).symm
    (rowProbe m w).support

theorem actual_row_selected_bit (m : Member) (w : Fin m.payload.group.length→Bool)
    (j : (keepScope (row m.b.q m.i)).small) :
    j∈leftSourceSelected m w ↔
      w ((NativePhysicalSlots.slots m.payload.flags).get
        (Fin.cast (picked_size m.payload (group_order_certificate m.b m.i m.inside)) j))=true := by
  unfold leftSourceSelected
  rw [keep_cast_member]
  simp only [rowProbe,NativeTestProjection.Query.support,Finset.mem_filter,Finset.mem_univ,true_and,
    Member.item,Payload.item,List.get_eq_getElem]
  exact picked_size m.payload (group_order_certificate m.b m.i m.inside)

/-- Consume the actual native test book metadata, including the precise
width cast forced by the existing certified physical row order. This
identifies the native signed factor on its exact source-chosen support. -/
theorem actual_left_loaded_row_factor (m : Member) (w : Fin m.payload.group.length→Bool)
    (p d : Nat) :
    MainDifferences.diff (rowProbe m w).job.selected (fun T=>
      trackJet p d (monomialCount (rowProbe m w).job.terms T : Int)) =
    MainDifferences.diff ((leftSourceSelected m w).map (scopeIncidence m.b.q m.i)) (fun T=>
      trackJet p d (monomialCount (liftRow m.b.q m.i) T : Int)) := by
  change MainDifferences.diff (rowProbe m w).support (fun T=>
    trackJet p d (monomialCount
      (transportTerms (picked_size m.payload (group_order_certificate m.b m.i m.inside))
        ((row m.b.q m.i).ts.map (keepScope (row m.b.q m.i)).compact)) T : Int)) = _
  rw [cast_row_difference]
  exact physical_row_factor m.b.q m.i (leftSourceSelected m w) p d

#print axioms actual_row_selected_bit
#print axioms actual_left_loaded_row_factor
end SharpETH.Compact.NativeSourceCount
