import P6C1NativeRails
import P6C1NativeTopology
import P6C1LegalSource

/-! Literal uncontracted F1 input tables for C1.  The program addresses the
emitted switch-row index, not a scalar labelled by the intended answer.
Reading a locally typed port word does not use any global copy relation. -/
namespace Paper6.C1
open F5R60 F5R61 F5R62.PhysicalEmit NativeRails

set_option autoImplicit false
set_option warningAsError true
set_option Elab.async false

variable {V E T : Type} [DecidableEq V] [DecidableEq T]

def vertexPosition (vs : Listing V) (a : V) : Fin vs.elems.length :=
  ⟨vs.elems.idxOf a, List.idxOf_lt_length_iff.mpr (vs.all a)⟩

@[simp] theorem vertexPosition_get (vs : Listing V) (a : V) :
    vs.elems[(vertexPosition vs a).val] = a :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (vs.all a))

/-- The actual row read, totalized outside the stated legal interface.
The theorem below never takes either bad-address branch. -/
def recordedBinaryTableRead (F : CNF V E T) (i : ℕ) (arg : Fin 2 → Bool) : Bool :=
  match F[i]? with
  | none => false
  | some r => if h : r.length = 2 then rowAt r (fun j => arg (Fin.cast h j)) else false

omit [DecidableEq V] [DecidableEq T] in
theorem recordedBinaryTableRead_at {F : CNF V E T} {i : ℕ} {r : Row V E T}
    (hr : F[i]? = some r) (w : Fin 2 → Bool) (hlen : r.length = 2) :
    recordedBinaryTableRead F i w = rowAt r (fun j => w (Fin.cast hlen j)) := by
  simp only [recordedBinaryTableRead, hr, dif_pos hlen]

def physicalAddress (vs : Listing V) (a : V) (rail : Bool) : Fin vs.elems.length × Bool :=
  (vertexPosition vs a,rail)

theorem physicalAddress_legal (G : RequestGraph V E T) (vs : Listing V)
    (es : Listing E) (ts : Listing T) (A : Fin vs.elems.length × Bool) (s : V → Bool) :
    ∃ r : Row V E T, (f1ActualCNF (withSwitchBits G s) vs es ts)[A.1.val]? = some r ∧
      r.length = 2 :=
  ⟨switchRow (withSwitchBits G s) vs.elems[A.1.val],
    switch_row_at_fixed_index G vs es ts A.1 s, rfl⟩

theorem physicalAddress_lookup (G : RequestGraph V E T) (vs : Listing V)
    (es : Listing E) (ts : Listing T) (s : V → Bool) (a : V) (rail : Bool) :
    recordedBinaryTableRead (f1ActualCNF (withSwitchBits G s) vs es ts)
      (physicalAddress vs a rail).1.val (switchAddress (physicalAddress vs a rail).2)
      = (if rail then s a else !(s a)) := by
  have hrow :
      (f1ActualCNF (withSwitchBits G s) vs es ts)[(vertexPosition vs a).val]? =
        some (switchRow (withSwitchBits G s) a) := by
    simpa only [vertexPosition_get] using switch_row_at_fixed_index G vs es ts (vertexPosition vs a) s
  change recordedBinaryTableRead (f1ActualCNF (withSwitchBits G s) vs es ts)
    (vertexPosition vs a).val (switchAddress rail) = _
  rw [recordedBinaryTableRead_at hrow _ rfl]
  exact switchRead_correct (withSwitchBits G s) a rail

def originalF1Table (G : RequestGraph V E T) (vs : Listing V)
    (es : Listing E) (ts : Listing T) : FixedRawTable V (Fin vs.elems.length × Bool) where
  address := physicalAddress vs
  legal A := ∀ s : V → Bool, ∃ r : Row V E T,
    (f1ActualCNF (withSwitchBits G s) vs es ts)[A.1.val]? = some r ∧ r.length = 2
  admitted j rail s := physicalAddress_legal G vs es ts (physicalAddress vs j rail) s
  lookup s A :=
    recordedBinaryTableRead (f1ActualCNF (withSwitchBits G s) vs es ts) A.1.val (switchAddress A.2)
  reads := physicalAddress_lookup G vs es ts

theorem originalF1_off_diagonal_legal_and_inconsistent
    (G : RequestGraph V E T) (vs : Listing V) (es : Listing E) (ts : Listing T)
    (a : V) (s : V → Bool) :
    (originalF1Table G vs es ts).legal (physicalAddress vs a false) ∧
      switchAddress false 0 = true ∧ switchAddress false 1 = false ∧
      ∀ (b : PrivatePos V E T → Bool) (d : Bool × Bool),
        b (.sw a 0) = true → b (.sw a 1) = false →
        ¬ PhysicalPrinted (withSwitchBits G s)
          (generatedPrintedCycles (withSwitchBits G s) vs es ts) b d :=
  ⟨fun x => physicalAddress_legal G vs es ts _ x, (switch_address_ports false).1,
    (switch_address_ports false).2,
    fun b d => off_diagonal_cannot_satisfy_copy_cycles (withSwitchBits G s) _ a b d⟩

#print axioms vertexPosition_get
#print axioms recordedBinaryTableRead_at
#print axioms physicalAddress_legal
#print axioms physicalAddress_lookup
#print axioms originalF1Table
#print axioms originalF1_off_diagonal_legal_and_inconsistent

end Paper6.C1

