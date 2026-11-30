import Paper7.PermissionBareRankedSource
import Paper7.DNNFExplicitNativeHalfFile

/-! The whole native exposure is printed from the original signed
graph, with its reserved and regular rows in the canonical common
host order. Both directions run the physical slot translator. -/
namespace Paper7.DNNF.Explicit.CanonicalHost.ExposedFile
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat Public NativeBinary
open NativeLayout SourceSeats ExposureSeats PermissionExposedFirstFit PermissionBareSegmentAddress
open PermissionBareRecordState PermissionBarePortSource PermissionBarePortNumber PermissionBarePortLookup
open PermissionBareVacantProgram PermissionBareWholeFile PermissionBareWholeSlots PermissionBareVacancyRank
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

variable (N:ℕ) [NeZero N]
abbrev SourcePort:=Port (wires N) (freeCount N)
noncomputable def physical (rev:Bool):SourcePort N→ℕ:=
  PermissionBarePortSource.value (wireId N).symm (core N) (freeIndex N).symm rev
noncomputable def records_ (rev:Bool):=PermissionBareRecordTable.fields (addressBits N) (result (physical N rev))
  (PermissionBarePortNumber.total (wires N) (freeCount N))

theorem old_source (i:Fin (wires N)) (s:Bool):
    seed (NativeLayout.place N ((wireId N).symm i,s))=
      wire (NativeLayout.capacity N) (endpointPair N) (NativeLayout.capacity N) (i.val,s):=by
  let j:=wireId N ((wireId N).symm i);have eq:j=i:=(wireId N).apply_symm_apply i
  exact (PermissionBareRankedSource.assigned_ (short N) (NativeLayout.pages N) 9 (indexed N) (degree N) (slack N) j s).trans (by rw [eq];rfl)

theorem free_source (j:Fin (freeCount N)):
    freeFlags N (seed ((freeIndex N).symm j).val)=true ∧
      PermissionExposedCompactRank.rank (freeFlags N) (seed ((freeIndex N).symm j).val)=j.val:=
  ⟨(vacancy_at N _).mpr ((freeIndex N).symm j).property,congrArg Fin.val ((freeIndex N).apply_symm_apply j)⟩

theorem counted:freeCount N=holeCount (NativeLayout.capacity N) (wires N) (NativeLayout.capacity N) (endpointPair N):=by
  change PermissionExposedCompactRank.rank (freeFlags N) (segCount N)=PermissionExposedCompactRank.rank (freeFlags N) _
  rw [(segs N).trans (array_single N).symm];rfl

theorem full_length:PermissionBarePortNumber.total (wires N) (freeCount N)=4*S N:=by
  have c:=capacity_ (NativeLayout.capacity N) (wires N) (NativeLayout.capacity N) (endpointPair N) le_rfl (fitsOld N)
  rw [←counted N] at c;replace c:=c.trans (array_single N);unfold PermissionBarePortNumber.total;omega

theorem computed (rev:Bool) (z:Variable N→Bool):
    view (rows 0 (PermissionBareLayoutFile.bank (source N z)) ((PermissionBareWholeFile.program rev widthT).rows (values N z)))
      (top.eval (values N z)) ((PermissionBareWholeFile.length widthT).eval (values N z))=records_ N rev:=by
  let v:=values N z;let m:=state N z
  obtain ⟨K,Q,R,n,_,_,w⟩:=measured N z
  have W:rows_.eval v≤2^widthT.eval v:=by
    rw [rows_,Term.times_value,show n₀.eval v=S N from n,show widthT.eval v=addressBits N from w]
    exact (field_fits N).le
  have h:=run_ rev widthT v m (wires N) (freeCount N) (endpointPair N) K Q R (wireId N).symm
    (NativeLayout.place N) (core N) (freeIndex N).symm (loaded N z).1 (fitsOld N) (old_source N) (free_source N) (counted N) W
  change view (rows 0 _ (_++_)) _ _=_;rw [rows_append]
  simpa only [show widthT.eval v=addressBits N from w] using h

omit N [NeZero N] in
theorem ordinary (rev:Bool):∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A d:ℕ,PrintsWithin D o f (fun l=>A*(l+1)^d) ∧
    ∀(N:ℕ) [NeZero N] (z:Variable N→Bool),Fields.bits (f (Fields.word (PinnedFile.file N z)))=records_ N rev:=by
  obtain ⟨D,o,f,A,d,time,print_⟩:=PermissionBareSliceFile.file (PermissionBareWholeFile.program rev widthT) top (PermissionBareWholeFile.length widthT)
  refine ⟨D,o,f,A,d,time,?_⟩;intro N _ z
  have src:PermissionIndexedFile.write (source N z)=PinnedFile.file N z:=congrArg PermissionIndexedFile.write (typed_source ..)
  have enough:N*N≤(PermissionIndexedFile.write (source N z)).length:=by rw [src];exact (PinnedFile.raw_lengths N z).2
  exact (src ▸ print_ (N*N) (source N z) enough).trans (computed N rev z)

end Paper7.DNNF.Explicit.CanonicalHost.ExposedFile
#print axioms Paper7.DNNF.Explicit.CanonicalHost.ExposedFile.ordinary
