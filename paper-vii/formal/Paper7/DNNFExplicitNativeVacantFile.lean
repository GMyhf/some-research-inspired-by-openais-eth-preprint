import Paper7.DNNFExplicitNativeSegmentOrder
import Paper7.PermissionBareVacantFile

/-! For the actual pinned graph, the whole signed CNF byte file alone
suffices to enumerate both padding complements and read every compact
free-segment index. The same run also returns the old endpoint bank. -/
namespace Paper7.DNNF.Explicit.NativeLayout
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
open PermissionExposedFirstFit PermissionBareVacantRows PermissionBareVacantProgram PermissionBareLayoutContinuation
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
variable (N:ℕ) [NeZero N]

def baseFlags:=vacant (capacity N) (wires N) (endpointPair N) (capacity N+capacity N)

theorem normalized (v:Fin 7→ℕ) (m:ℤ→Bool) (q R K:ℕ) [NeZero q] (a:ℕ)
    (qr:q=buckets N) (rr:R=capacity N) (kk:K=wires N)
    (both:Atlas after_ n₀ v m (vacant R K (ends (q:=q) (indexed N)) R) ∧
      Atlas second n₁ v m (vacant R K (ends (q:=q) (indexed N)) (R+R)) ∧ returned R K a (ends (q:=q) (indexed N)) m):
    Atlas after_ n₀ v m (freeFlags N) ∧ Atlas second n₁ v m (baseFlags N) ∧
      returned (capacity N) (wires N) a (endpointPair N) m:=by
  subst q R K;exact both

omit N [NeZero N] in
theorem signed_files:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
    PrintsWithin D o f (fun l=>A*(l+1)^e) ∧ ∀(N:ℕ) [NeZero N] (z:Variable N→Bool),
      let v:=env (fileRows N z);let m:=outputRAM N z f
      Atlas after_ n₀ v m (freeFlags N) ∧ Atlas second n₁ v m (baseFlags N) ∧
        returned (capacity N) (wires N) (NativeLayout.start N z) (endpointPair N) m:=by
  obtain ⟨D,o,f,A,e,print_,read_⟩:=PermissionBareVacantProgram.ordinary
  refine ⟨D,o,f,A,e,print_,?_⟩;intro N _ z
  let F:=fileRows N z
  have input:PermissionIndexedFile.write F=PinnedFile.file N z:=congrArg PermissionIndexedFile.write (typed_source N z)
  have enough:N*N≤(PermissionIndexedFile.write F).length:=by rw [input];exact (PinnedFile.raw_lengths N z).2
  have actual:=read_ (N*N) F enough (three_rows N z) (packing_space N z)
  let q:=PermissionExposedRawLayoutFile.bins_ F;let R:=PermissionExposedRawLayoutFile.slots_ F;let K:=PermissionDiagonalOrder.total F
  change Atlas after_ n₀ (env F) _ (vacant R K (PermissionExposedBucketEndpoint.endpoint (q:=q) F) R) ∧
    Atlas second n₁ (env F) _ (vacant R K (PermissionExposedBucketEndpoint.endpoint (q:=q) F) (R+R)) ∧
    returned R K (NativeLayout.start N z) (PermissionExposedBucketEndpoint.endpoint (q:=q) F)
      (NativeBinary.memory (Fields.bits (f (Fields.word (PermissionIndexedFile.write F))))) at actual
  rw [exact_pair N z,input] at actual
  exact normalized N (env F) (outputRAM N z f) q R K (NativeLayout.start N z)
    (bucket_rows N z) (slot_rows N z) (file_wires N z) actual

end Paper7.DNNF.Explicit.NativeLayout
#print axioms Paper7.DNNF.Explicit.NativeLayout.signed_files
