import Paper7.AlgebraPermissionExposedEnvelopeFields
import Paper7.AlgebraPermissionExposedCallReturn

/-! Copy the original formula and its exact raw suffix to fresh RAM.
The leading blank work register is generated on the empty part of the
same tape. No copy of either source block is supplied by the caller. -/
namespace Paper7.PermissionExposedEnvelopeMove
open NativeBinary DefinitionalCNF PermissionIndexedFile PermissionExposedEnvelopeFields
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

theorem padded (xs ys:List Bool) (src b w:ℕ) (fresh:xs.length≤b) (sep:src+ys.length≤b+w)
    (given:view (memory xs) src ys.length=ys):
    let out:=rows 0 (memory xs) (copyRows ys.length src (b+w))
    view out b (w+ys.length)=List.replicate w false++ys:=by
  let m:=memory xs;let out:=rows 0 m (copyRows ys.length src (b+w))
  have head:view out b w=List.replicate w false:=by
    rw [view_ofFn,←List.ofFn_const];apply congrArg List.ofFn;funext i
    exact (copy_other ys.length src (b+w) (b+i.val) m (.inl (Nat.add_lt_add_left i.isLt _))).trans
      (memory_blank xs _ (.inr (by omega)))
  have tail:view out (b+w) ys.length=ys:=(copy_value _ _ _ m (.inl sep)).trans given
  dsimp only;rw [view_append];exact congrArg₂ List.append head tail

theorem input {n:ℕ} (F:CNF (Fin n)) (ys:List Bool) (b:ℕ) (fresh:(wrap F ys).length≤b):
    let src:=(write F).length+1;let rest:=write F++ys;let w:=n+1
    let out:=rows 0 (memory (wrap F ys)) (copyRows rest.length src (b+w))
    view out b (w+rest.length)=PermissionExposedRawPostCore.preBytes F++ys:=by
  have total:=size F ys
  have len:(write F++ys).length=(write F).length+ys.length:=List.length_append
  exact (padded (wrap F ys) (write F++ys) ((write F).length+1) b (n+1) fresh
    (by rw [len];omega) (suffix_ F ys)).trans (List.append_assoc ..).symm

#print axioms input
end Paper7.PermissionExposedEnvelopeMove
