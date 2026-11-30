import Paper7.DNNFExplicitPinnedRawShape
import Paper7.DNNFExplicitNativeSourceEndpoints
import Paper7.PermissionBarePackingFile

/-! The counted bare standard input is the original signed CNF.
The resulting bytes are the public endpoint, color and threshold bank
of the very same allocation used in both observed layouts. -/
namespace Paper7.DNNF.Explicit.NativeLayout
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open PermissionExposedFirstFit PermissionExposedPackingBits PermissionExposedAutomaticLayout

def returned {q:ℕ} [NeZero q] (r K a:ℕ) (es:ℕ→Pair q) (m:ℤ→Bool):Prop:=
  (∀i<K,∀b<q+2,∀c:Fin q,∀t<r,m (a+PermissionExposedPackingBits.place (2*K*q) q r i b c.val t:ℕ)=values r es i b c.val t) ∧
  (∀i<K,∀c:Fin q,∀s:Bool,m (a+data 0 q i s.toNat c.val:ℕ)=decide (c=PermissionExposedFirstFit.owner (es i) s))

variable (N:ℕ) [NeZero N]
theorem exchange (q r K a:ℕ) [NeZero q] (m:ℤ→Bool) (count:K=wires N) (nr:r=capacity N) (nq:q=buckets N)
    (run:returned r K a (ends (q:=q) (indexed N)) m):returned (capacity N) (wires N) a (endpointPair N) m:=by
  subst K r q;exact run

def start (z:Variable N→Bool):=address (fileRows N z)
def outputRAM (z:Variable N→Bool) (f:Input→Input):=
  NativeBinary.memory (Fields.bits (f (Fields.word (PinnedFile.file N z))))
omit N [NeZero N] in
theorem original_ports:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
    PrintsWithin D o f (fun l=>A*(l+1)^e) ∧
    ∀(N:ℕ) [NeZero N] (z:Variable N→Bool),returned (capacity N) (wires N) (start N z) (endpointPair N) (outputRAM N z f):=by
  obtain ⟨D,o,f,A,e,print_,read_⟩:=PermissionBarePackingFile.original
  refine ⟨D,o,f,A,e,print_,?_⟩;intro N _ z
  let F:=fileRows N z
  have input:PermissionIndexedFile.write F=PinnedFile.file N z:=congrArg PermissionIndexedFile.write (typed_source N z)
  have enough:N*N≤(PermissionIndexedFile.write F).length:=by rw [input];exact (PinnedFile.raw_lengths N z).2
  have actual:=read_ (N*N) F enough (three_rows N z) (packing_space N z)
  let q:=PermissionExposedRawLayoutFile.bins_ F;let r:=PermissionExposedRawLayoutFile.slots_ F
  change returned r (PermissionDiagonalOrder.total F) (start N z) (PermissionExposedBucketEndpoint.endpoint (q:=q) F)
    (NativeBinary.memory (Fields.bits (f (Fields.word (PermissionIndexedFile.write F))))) at actual
  rw [exact_pair N z,input] at actual
  exact exchange N q r _ _ _ (file_wires N z) (slot_rows N z) (bucket_rows N z) actual

end Paper7.DNNF.Explicit.NativeLayout
#print axioms Paper7.DNNF.Explicit.NativeLayout.original_ports
