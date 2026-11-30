import Paper7.PermissionBareHeaderFile
import Paper7.PermissionFixedPhysicalMap
import Paper7.AlgebraPermissionExposedAnswerPrefix

/-! Decode a self-delimiting answer in an ordinary fully emitted window. -/
namespace Paper7.PermissionRightDeclaredWindow
open NativeBinary PermissionExposedReplySlice CircuitLanguages CircuitLanguages.Preparation
open Relativized Counter ReductionLanguages
theorem capture (m:ℤ→Bool) (out:List Bool) (K:ℕ) (head:Head m 0 out.length)
    (bytes:view m (out.length+1) out.length=out) (room:2*out.length+1≤K):
    ∃tail,NativeFamilyWindowFile.cells m K=Tagged.pairWord out tail:=by
  let n:=out.length
  have raw:NativeFamilyWindowFile.cells m K=view m 0 K:=by
    rw [view_ofFn];apply List.ext_getElem
    · simp [NativeFamilyWindowFile.cells]
    · intro i hi hj;simp only [NativeFamilyWindowFile.cells,List.getElem_map,List.getElem_range,List.getElem_ofFn,Nat.zero_add]
  have ones:view m 0 n=List.replicate n true:=by
    rw [view_ofFn];apply List.ext_getElem
    · simp
    · intro i hi hj;rw [List.getElem_ofFn,List.getElem_replicate];exact head.1 i (by simpa only [List.length_ofFn] using hi)
  have pre:view m 0 (n+1)=Fields.unary n:=by
    rw [view_append,ones];change _++[m (0+n:ℕ)]=_++[false];rw [head.2]
  let r:=K-(n+1+n)
  refine ⟨view m (n+1+n) r,?_⟩
  have split:K=(n+1)+(n+r):=by dsimp [r,n];omega
  rw [raw,split,view_append,Nat.zero_add,pre,view_append,bytes];rfl
#print axioms capture
end Paper7.PermissionRightDeclaredWindow

