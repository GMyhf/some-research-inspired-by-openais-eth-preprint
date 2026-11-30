import Paper7.DNNFExplicitNativePositions
import Paper7.AlgebraPermissionExposedBucketEndpoint
import Paper7.AlgebraPermissionExposedRawLayoutFile

/-! The two bucket identifiers physically decoded from the original
literal pointer and row ordinal are exactly the two identifiers in
the signed host's public first-fit allocation. -/
namespace Paper7.DNNF.Explicit.NativeLayout
open DefinitionalCNF PermissionDiagonalOrder
open PermissionExposedFirstFit PermissionExposedBucketEndpoint PermissionExposedGeometry
variable (N:ℕ) [NeZero N] (z:Variable N→Bool)

theorem site_rows:s (fileRows N z)=sites N:=by
  rw [s,Fintype.card_fin,rows_length];rfl
theorem port_rows:m (fileRows N z)=2*wires N:=by rw [m,measured,file_wires]
theorem short_rows:k (fileRows N z)=short N:=by rw [k,site_rows,port_rows];rfl
theorem page_rows:b (fileRows N z)=pages N:=by rw [b,site_rows,port_rows,pages_eq];rfl
theorem bucket_rows:PermissionExposedRawLayoutFile.bins_ (fileRows N z)=buckets N:=by unfold PermissionExposedRawLayoutFile.bins_;rw [short_rows];rfl
theorem slot_rows:PermissionExposedRawLayoutFile.slots_ (fileRows N z)=capacity N:=by unfold PermissionExposedRawLayoutFile.slots_;rw [short_rows,page_rows];rfl

theorem source_owner (w:Wire N) (a:Bool):
    node (fileRows N z) (numbering (fileRows N z) (position N z w)) a=(siteId N (NativeLayout.owner N (w,a))).val:=by
  rw [node,Equiv.symm_apply_apply,at_variable]
  rcases w with i|⟨e,h⟩ <;>cases a <;>rfl

theorem exact_pair {q:ℕ} [NeZero q]:
    PermissionExposedBucketEndpoint.endpoint (q:=q) (fileRows N z)=ends (q:=q) (indexed N):=by
  funext i
  by_cases lo:i<wires N
  · let w:Wire N:=(wireId N).symm ⟨i,lo⟩
    have num:(wireId N w).val=i:=congrArg Fin.val ((wireId N).apply_symm_apply _)
    let j:=numbering (fileRows N z) (position N z w)
    have ji:j.val=i:=(chronological N z w).trans num
    have owner_ (a:Bool):PermissionExposedFirstFit.owner (PermissionExposedBucketEndpoint.endpoint (q:=q) (fileRows N z) i) a=
        PermissionExposedFirstFit.owner (ends (q:=q) (indexed N) i) a:=by
      rw [←ji,PermissionExposedBucketEndpoint.endpoint,actual_owner,ji,←num,actual_owner]
      apply Fin.ext
      change _%q=_%q
      apply congrArg (·%q)
      rw [PermissionExposedBucketEndpoint.actual,source_owner]
      change _=(siteId N (NativeLayout.owner N ((wireId N).symm (wireId N w),a))).val
      rw [Equiv.symm_apply_apply]
    exact Prod.ext (owner_ false) (owner_ true)
  · unfold PermissionExposedBucketEndpoint.endpoint ends
    rw [dif_neg (by rw [file_wires];exact lo),dif_neg lo]

theorem three_rows:∀c∈fileRows N z,c.length≤3:=by
  intro c hc
  change c∈singles N z++doubles N at hc
  rcases List.mem_append.mp hc with h|h
  · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h;simp
  · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h;simp

theorem packing_space:
    let F:=fileRows N z;let q:=PermissionExposedRawLayoutFile.bins_ F;let r:=PermissionExposedRawLayoutFile.slots_ F
    let es:=PermissionExposedBucketEndpoint.endpoint (q:=q) F
    ∀i<total F,∃c,fits r (state r es i) (es i) c:=by
  let F:=fileRows N z;let q:=PermissionExposedRawLayoutFile.bins_ F
  let A:=9*(sites N/q+1);let R:=PermissionExposedRawLayoutFile.slots_ F
  have room:A+A<(R-1)*q:=by dsimp only [A,q,R,F];rw [slot_rows,bucket_rows];exact slack N
  have both:=exact_pair (q:=q) N z
  dsimp only
  rw [both,file_wires]
  intro i hi
  refine ⟨color R (ends (q:=q) (indexed N)) i,fits_color R A _ i room ?_⟩
  intro u
  exact ((monotone_mass _ u) hi.le).trans (sparse (indexed N) 9 (degree N) u)

end Paper7.DNNF.Explicit.NativeLayout
#print axioms Paper7.DNNF.Explicit.NativeLayout.exact_pair
#print axioms Paper7.DNNF.Explicit.NativeLayout.packing_space
