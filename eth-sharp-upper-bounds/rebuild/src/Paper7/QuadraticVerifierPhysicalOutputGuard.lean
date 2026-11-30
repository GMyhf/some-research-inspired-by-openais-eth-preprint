import Paper7.NativeFamilyGuardTemplate
import Paper7.NativeBinaryView

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Exported
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat NativeBinary

/-- Protect a specified resident prefix even when a run changes no small addresses. -/
def ceiling (F : Family k) (flag fence : Term k):=(NativeFamilyGuard.ceiling F flag).plus (fence.plus (.constant 1))
def guard (F : Family k) (flag fence : Term k):Family k:=
  let cap:=ceiling F flag fence
  .seq (gateTemplate flag flag cap (fun x _=>x)) (NativeFamilyGuard.bodyT F cap)
theorem guarded (F : Family k) (flag fence : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (j : ℕ) (small:j≤fence.eval v):
    rows 0 m ((guard F flag fence).rows v) j=if m (flag.eval v) then rows 0 m (F.rows v) j else m j:=by
  let cap:=ceiling F flag fence;have bound:=NativeFamilyGuard.inside_ceiling F flag v
  have big (i : ℕ) (h:i<(NativeFamilyGuard.ceiling F flag).eval v):i<cap.eval v:=by
    change i<(NativeFamilyGuard.ceiling F flag).eval v+(fence.eval v+1);omega
  have reasonable:j<cap.eval v:=by change j<(NativeFamilyGuard.ceiling F flag).eval v+(fence.eval v+1);omega
  have text:((guard F flag fence).rows v)=NativeFamilyGuard.code (cap.eval v) (flag.eval v) (F.rows v):=by
    simp only [guard,Family.rows,gateTemplate,NativeFamilyGuard.body_printed,NativeFamilyGuard.code,gate,List.singleton_append];rfl
  rw [text];apply NativeFamilyGuard.value _ _ _ _ _ _ reasonable
  intro r hr;obtain ⟨x,y,z⟩:=bound r hr;exact ⟨big _ x,big _ y,big _ z⟩

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Exported
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Exported.guarded

