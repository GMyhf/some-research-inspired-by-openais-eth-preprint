import FixedFinalProducerSplice
import ActualVertexDispatch

set_option maxHeartbeats 2500000

noncomputable section
namespace SharpETH.Fixed.ConcreteNative
open Paper7 NativeDfsActive NativeDfsActive.History NativeDfsControl.Files
open CanonicalDispatch CodeNormalization Concrete Incidence NativeIncidence PreparedBank
open scoped Classical

/-- The typed specification of the callback bank of the same emitted graph. -/
def hardPrepared (k : Nat) (i : HardInput k) : NativePrepared (max k 3) :=
  let cs := hardClauses k i
  let h := hardClauseProperties k i
  let hp := hard_n_positive i.val i.property.2.1
  ⟨_, _, i.val.n, input cs h.1 h.2.1 hp, emittedKind cs,
   concrete_arity_guard cs h.1 h.2.1 hp k (inputWidth (hardAsPos k i)),
   by have hpos := hp; omega⟩

theorem hard_descriptor_is_native_bank (k : Nat) (i : HardInput k) :
    (hardDescriptor k i).g.descriptor =
      NativeCallbackBank.descriptor (hardPrepared k i).shape i.val.n := rfl

theorem hard_producer_from_metadata_bytes (k : Nat)
    (metadata : ∀ i : HardInput k,
      rawMetadataFile (max k 3) (hardCP k i) =
        sourceFile (hardPrepared k i).shape (hardPrepared k i).signatures i.val.n) :
    Computes (fun i : HardInput k=>src i.val) (fun i=>(hardDescriptor k i).source) := by
  apply hard_raw_of_bank
  have realMetadata := ((raw_metadata (max k 3)).reindex (hardCP k)).congr metadata
  have realBank := (actual_native_descriptor_file (max k 3)).reindex (hardPrepared k)
  exact (realMetadata.then_ realBank).congr
    (fun i=>(hard_descriptor_is_native_bank k i).symm)

#print axioms hard_descriptor_is_native_bank
#print axioms hard_producer_from_metadata_bytes
end SharpETH.Fixed.ConcreteNative
