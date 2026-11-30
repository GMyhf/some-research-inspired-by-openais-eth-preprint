import FixedHardInterface
import GraphBytesBinding
import CanonicalScopeDischarge
import CanonicalBodyComputes

set_option maxHeartbeats 2000000

noncomputable section
namespace SharpETH.Fixed.ConcreteNative
open Paper7 NativeDfsActive NativeDfsActive.History
open Paper7.NativeDfsControl.Files
open CanonicalDispatch CodeNormalization Producer
open scoped Classical

/-- A true eligible ragged input, not just the graph dimensions. -/
def hardCP (k : ℕ) (i : HardInput k) : LegalClauseBank :=
  let h := hard_no_empty i.val i.property.2.1
  ⟨i.val.n,k,i.val.rows,hard_n_positive i.val i.property.2.1,
    List.length_pos_iff.mpr h.1,
    (fun j => List.length_pos_iff.mpr (h.2 _ (List.get_mem i.val.rows j))),
    fun j c mem => inputLegal i.val _ (List.get_mem i.val.rows j) c mem⟩

theorem hard_ragged_source (k : ℕ) :
    Computes (fun i : HardInput k=>src i.val) (LegalClauseBank.source ∘ hardCP k) :=
  (SharpUpper.Canonical.computes_cp_bytes k).reindex
    (fun i : HardInput k => (i.val.n,i.val.rows))

/-- Adjoining the separately produced actual callback bank to independently
produced canonical geometry gives the full raw CP74 descriptor word. -/
theorem hard_raw_of_bank (k : ℕ)
    (bank : Computes (LegalClauseBank.source ∘ hardCP k)
      (fun i : HardInput k=>(hardDescriptor k i).g.descriptor)) :
    Computes (fun i : HardInput k=>src i.val)
      (fun i=>(hardDescriptor k i).source) := by
  have raw := raw_from_verified_descriptor
    (hardCP k) (fun i=>i.val.F) (hardClauses k)
    (fun i=>(orderedClauses_length (hardCP k i) i.val.exactRows).symm)
    (fun i=>(hardClauseProperties k i).1)
    (fun i=>(hardClauseProperties k i).2.1)
    (fun i=>canonical_scope_match (hardCP k i) i.val.exactRows i.property.1)
    (fun i=>(hardDescriptor k i).g.descriptor)
    (fun i=>emittedKind (hardClauses k i)) bank
  exact (hard_ragged_source k).then_ raw

#print axioms hard_ragged_source
#print axioms hard_raw_of_bank
end SharpETH.Fixed.ConcreteNative
