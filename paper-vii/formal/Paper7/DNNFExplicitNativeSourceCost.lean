import Paper7.DNNFExplicitNativeJoinedFile
import Paper7.DNNFExplicitPinnedSource
import Paper7.CircuitLanguageCountReduction

/-! The full common layout file from the original independent input
word. The real first output becomes the second physical input and its
actual size is bounded by the first clock. -/
namespace Paper7.DNNF.Explicit.CanonicalHost.JoinedSeats
open NativeLayout CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

theorem source_machine:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C d:ℕ,PrintsWithin D o f (fun n=>C*(n+1)^d) ∧
    ∀(N:ℕ) [NeZero N] (z:Variable N→Bool),Fields.bits (f (PinnedFile.signs N z))=bytes N z:=by
  obtain ⟨a,b,first,src⟩:=PinnedFile.uniform_file
  obtain ⟨D,i,g,c,d,second,geom⟩:=ordinary
  let P:=fun n=>a*(n+1)^b;let R:=fun n=>c*(n+P n+1)^d
  have bound (x:Input):(Fields.word (WordSimulation.PackedLog.Reply.PublicFile.Raw.original PinnedFile.generator x)).1≤x.1+P x.1:=Decoder.size (first x)
  have both:=compose first second (W:=R) (fun x=>Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right (bound x) 1) d))
  have time:PolyBound (fun n=>P n+1+R n):=by
    unfold R P
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,e,upper⟩:=time
  let A:=WordSimulation.PackedLog.Reply.PublicFile.Raw.machine PinnedFile.generator
  let o:=WordSimulation.PackedLog.Reply.PublicFile.Raw.port PinnedFile.generator
  let input:=fun x=>Fields.word (WordSimulation.PackedLog.Reply.PublicFile.Raw.original PinnedFile.generator x)
  refine ⟨call A o D,slot o i,g∘input,C,e,?_,?_⟩
  · intro x;obtain ⟨t,ht,rest⟩:=both x;exact ⟨t,ht.trans (upper x.1),rest⟩
  · intro N _ z;change Fields.bits (g (Fields.word (WordSimulation.PackedLog.Reply.PublicFile.Raw.original PinnedFile.generator (PinnedFile.signs N z))))=_
    rw [src N z];exact geom N z

theorem entry_size (N:ℕ) [NeZero N]:(entries N).length=4*S N*(2*addressBits N+1):=PermissionBareRecordTable.field_count ..
theorem file_size (N:ℕ) [NeZero N] (z:Variable N→Bool):(bytes N z).length≤(PinnedFile.file N z).length+
    (3*(2^131072+2*PermissionUniversalLinearSize.constant)*(24*(N*N)+2))*(2*addressBits N+1):=by
  have h:4*S N≤3*(2^131072+2*PermissionUniversalLinearSize.constant)*(24*(N*N)+2):=
    (records N).trans_le ((physical_size N).symm.trans_le (linear N))
  rw [bytes,List.length_append,entry_size]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

end Paper7.DNNF.Explicit.CanonicalHost.JoinedSeats
#print axioms Paper7.DNNF.Explicit.CanonicalHost.JoinedSeats.source_machine
