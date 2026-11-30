import Paper7.PermissionBareRecordState
import Paper7.DNNFExplicitNativeAddressWidth
import Paper7.DNNFExplicitNativeBaselineNumbers

/-! The original standard CNF determines each dimension and every
read-only bank needed by the two compact physical output tables. -/
namespace Paper7.DNNF.Explicit.CanonicalHost
open NativeLayout PermissionDiagonalOrder PermissionIndexedFile
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter
open PermissionBareVacantProgram PermissionBareVacancyLookup PermissionBareLayoutContinuation PermissionBareRecordState
open PermissionExposedSourceFlags (B)
open PermissionExposedRawLayoutFile (bins_ slots_)
variable (N:ℕ) [NeZero N] (z:Variable N→Bool)

abbrev source:=fileRows N z
def values:=env (source N z)
def state:=PermissionBareRecordState.bank (source N z)
def widthT:Term 7:=B.up.up.up.plus (.constant extra)
def padsT:Term 7:=n₀.minus count
theorem measured:
    count.eval (values N z)=wires N ∧ bins.eval (values N z)=buckets N ∧ slots.eval (values N z)=NativeLayout.capacity N ∧
      n₀.eval (values N z)=S N ∧ n₁.eval (values N z)=2*S N ∧ padsT.eval (values N z)=pads N ∧ widthT.eval (values N z)=addressBits N:=by
  let F:=source N z;let v:=values N z
  obtain ⟨k,q,r,_,_⟩:=fields F
  have kk:count.eval v=wires N:=k.trans (file_wires N z)
  have qq:bins.eval v=buckets N:=q.trans (bucket_rows N z)
  have rr:slots.eval v=NativeLayout.capacity N:=r.trans (slot_rows N z)
  obtain ⟨_,one,two,_,_⟩:=sizes v
  rw [qq,rr] at one two
  have s₁:n₁.eval v=2*S N:=two.trans (by unfold S W;ring)
  have s₀:n₀.eval v=S N:=one
  refine ⟨kk,qq,rr,s₀,s₁,?_,?_⟩
  · change n₀.eval v-count.eval v=pads N;rw [s₀,kk,regular_count]
  · have orig:PermissionIndexedFile.width (N*N) (source N z).length=PinnedFile.digits N:=by
      rw [show source N z=PinnedFile.ordinary N z from typed_source ..];exact PinnedFile.source_size .. 
    change B.up.up.up.eval (env F)+extra=_
    simp only [env,Term.lifted]
    change PermissionIndexedFile.width (N*N) F.length+extra=PinnedFile.digits N+extra
    rw [show PermissionIndexedFile.width (N*N) F.length=PinnedFile.digits N from orig]

theorem restore (q R K:ℕ) [NeZero q] (v:Fin 7→ℕ) (m:ℤ→Bool) (qq:q=buckets N) (rr:R=NativeLayout.capacity N)
    (kk:K=wires N) (run:all v q R K (PermissionExposedFirstFit.ends (q:=q) (indexed N)) m):
    all v (buckets N) (NativeLayout.capacity N) (wires N) (endpointPair N) m:=by subst q R K;exact run

theorem loaded:
    all (values N z) (buckets N) (NativeLayout.capacity N) (wires N) (endpointPair N) (state N z) ∧
      agree (PinnedFile.file N z).length (state N z) (NativeBinary.memory (PinnedFile.file N z)):=by
  let F:=source N z
  have run:=ready F (three_rows N z) (packing_space N z)
  have input:PermissionIndexedFile.write F=PinnedFile.file N z:=congrArg PermissionIndexedFile.write (typed_source ..)
  obtain ⟨at_,orig⟩:=run;rw [exact_pair N z] at at_
  exact ⟨restore N (bins_ F) (slots_ F) (total F) (values N z) (state N z) (bucket_rows N z)
    (slot_rows N z) (file_wires N z) at_,input ▸ orig⟩

end Paper7.DNNF.Explicit.CanonicalHost
#print axioms Paper7.DNNF.Explicit.CanonicalHost.loaded
