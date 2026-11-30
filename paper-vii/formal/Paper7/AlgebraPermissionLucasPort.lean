import Paper7.AlgebraPermissionLucasFile

/-! A single response port accepts every positive native precision,
whose entire raw word supplies that many physical data bits. -/
namespace Paper7.PermissionLucasPort
open FinitePrecision NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages Preparation ReductionLanguages PermissionUniversalPathRead
def input (p d k b e j h n:ℕ) (x:Word p):Input:=RawFamily.binarySource (by decide:8≤252)
  (PermissionLucasFile.dimensions (p-1) d k b e j h n) (encode p x)

def Reads (f:Input→Input):Prop:=∀(p d k b e j h n:ℕ) (x:Word p) (y:ℤ),
    0<p → n+2≤d → 2*((2:ℤ)^k*y).natAbs<2^p → x=(((padding b e j:ℕ):ℤ)*((2:ℤ)^k*y):ℤ) →
    Fields.bits (f (input p d k b e j h n x))=BitStream.low (n+1) (PermissionUniversalPathRead.read p d k b e j h x) []
theorem ordinary:∃Q:Decider,∃o:Fin Q.k,∃f:Input→Input,∃C er:ℕ,PrintsWithin Q o f (fun a=>C*(a+1)^er) ∧ Reads f:=by
  obtain ⟨Q,o,f,C,er,time,value⟩:=PermissionLucasFile.ordinary
  refine ⟨Q,o,f,C,er,time,?_⟩;intro p d k b e j h n x y positive
  cases p with
  | zero=>omega
  | succ s=>exact value s d k b e j h n x y

theorem size (p d k b e j h n:ℕ) (x:Word p) (pos:0<p):
    (input p d k b e j h n x).1=(2*p+d+k+b+e+j+h+n)*8:=by
  cases p with
  | zero=>omega
  | succ s=>
    exact (PermissionLucasFile.size s d k b e j h n x).trans (congrArg (·*8) (by omega))

#print axioms ordinary
end Paper7.PermissionLucasPort
