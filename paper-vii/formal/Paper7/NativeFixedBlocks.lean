import Paper7.NativeMomentSource

/-! The whole actual output file follows from its complete ordered
list of equal-width blocks, including the empty list and width zero. -/
namespace Paper7.NativeFixedBlocks
open NativeBinary

theorem collected (h N a:ℕ) (xs:ℕ→List Bool) (m:ℤ→Bool)
    (fields:∀i,i<N → view m (a+h*i) h=xs i):
    view m a (N*h)=NativeMoment.blocks N xs:=by
  induction N with
  | zero=>simp only [Nat.zero_mul,view,NativeMoment.blocks,List.range_zero,List.flatMap_nil]
  | succ N ih=>
    have first:=ih (fun i hi=>fields i (by omega))
    have last:=fields N (by omega)
    have split:NativeMoment.blocks (N+1) xs=NativeMoment.blocks N xs++xs N:=by
      simp only [NativeMoment.blocks,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rw [Nat.add_mul,Nat.one_mul,view_append,split,first,Nat.mul_comm N h,last]

#print axioms collected
end Paper7.NativeFixedBlocks
