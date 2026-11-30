import Paper7.AlgebraPermissionLucasMarkedRead
import Paper7.AlgebraPermissionLucasPort

/-! One standard ordinary machine removes the signed Lucas marker
from a complete original reply. Its input format is the same as the
unmarked port, with the stripped original edge count in field seven. -/
namespace Paper7.PermissionLucasMarkedPort
open FinitePrecision NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  CircuitLanguages Preparation ReductionLanguages PermissionUniversalPathRead PermissionLucasFile
def machine:=PermissionLucasMarkedRead.program s k d h (.constant 0) base b e j
def address:=PermissionLucasMarkedRead.out s k d h base b e j
def Reads (f:Input→Input):Prop:=∀(p d k b e j h n:ℕ) (x:Word p) (y:ℤ),
    0<p → n+2≤d → 2*((2:ℤ)^k*(y*PermissionLucasMarker.value d)).natAbs<2^p →
    x=(((padding b e j:ℕ):ℤ)*((2:ℤ)^k*(y*PermissionLucasMarker.value d)):ℤ) →
    Fields.bits (f (PermissionLucasPort.input p d k b e j h n x))=BitStream.low (n+1) (PermissionUniversalMarkedLinear.read p d k b e j h x) []
theorem ordinary:∃Q:Decider,∃o:Fin Q.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin Q o f (fun a=>C*(a+1)^e) ∧ Reads f:=by
  obtain ⟨Q,o,f,C,er,time,ret⟩:=PermissionExposedSliceFile.ordinary machine (by decide) address countWidth
  refine ⟨Q,o,f,C,er,time,?_⟩
  intro p D K B E J H N x y pos long small nominal
  cases p with
  | zero=>omega
  | succ S=>
    let v:=dimensions S D K B E J H N;let xs:=encode (S+1) x;let m:=memory xs
    let w:=(PermissionLucasMarkedRead.width s d h).eval v
    have obs:view m 0 (S+1)=xs:=by have r:=memory_view xs;rw [show xs.length=S+1 from encode_length _] at r;exact r
    have result:=PermissionLucasMarkedRead.computed s k d h (.constant 0) base b e j v m x y (by change 0<D;omega)
      small nominal (by change 0+(S+1)≤S+1;omega) obs
    have G:(PermissionLucasMarkedRead.guard s d).eval v=S+D*6+3:=by
      simp only [PermissionLucasMarkedRead.guard,Term.plus,Term.times_value,Term.eval,Bin.eval];rfl
    have enough:N+1≤w:=by
      change N+1≤(PermissionLucasReadResidue.levelT (PermissionLucasMarkedRead.guard s d) d h).eval v+1
      rw [PermissionLucasReadResidue.level_value,G];change N+1≤PermissionLucasBudget.level (S+D*6+3) D H+1
      unfold PermissionLucasBudget.level;omega
    exact (ret v xs).trans (PermissionLucasFile.prefix_ _ _ w (N+1) _ enough result)

#print axioms ordinary
end Paper7.PermissionLucasMarkedPort
