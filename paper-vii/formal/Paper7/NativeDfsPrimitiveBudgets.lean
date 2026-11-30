import Paper7.NativeDfsRootedStorage
/-! Common polynomial register budget for the real source, emitted
message, node-dispatch code and external callback at a reached frame. -/
namespace Paper7.NativeDfsActive.Storage
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeDfsActive.History NativeDfsNetwork
structure Primitive where
  rooted:ℕ
  power:ℕ
  enter:ℕ
  enterPower:ℕ
  frames:ℕ
  framePower:ℕ
  leaf:ℕ
  leafPower:ℕ
  node:ℕ
  nodePower:ℕ

def Primitive.bytes (q:Primitive) (N:ℕ):=q.rooted*(N+1)^q.power
def Primitive.event (q:Primitive) (N:ℕ):=q.bytes N+4+q.enter*(q.bytes N+1)^q.enterPower
def Primitive.frame (q:Primitive) (N:ℕ):=q.frames*(q.bytes N+1)^q.framePower
def Primitive.direct (q:Primitive) (N:ℕ):=q.leaf*(q.bytes N+1)^q.leafPower
def Primitive.dispatch (q:Primitive) (N:ℕ):=q.node*(q.bytes N+q.event N+1)^q.nodePower
def Primitive.repetitions (q:Primitive) (N:ℕ):=6*(q.direct N+784*(38*N+1))
def Primitive.total (q:Primitive) (N:ℕ):=q.event N+q.frame N+q.direct N+q.dispatch N+q.repetitions N

theorem Primitive.polynomial (q:Primitive):PolyBound q.total:=by
  unfold total dispatch repetitions event frame direct bytes
  repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow

theorem Primitive.covers (q:Primitive) {N P:ℕ} (pay:q.total N≤P):
    q.bytes N+2≤P ∧ q.event N≤P ∧ q.frame N≤P ∧
    q.dispatch N+q.direct N≤P ∧ q.dispatch N+q.repetitions N≤P:=by
  unfold total at pay;have h:q.bytes N+2≤q.event N:=by unfold event;omega
  omega

theorem original_sites (a:Leaf) (legal:Legal a):a.n.graph.V+a.n.graph.H≤38*R a.h.g:=by
  have l:=legal.bounds.charge;have v:=vertex_budget a.h.g
  unfold Directory.charge at l v;omega

end Paper7.NativeDfsActive.Storage
#print axioms Paper7.NativeDfsActive.Storage.Primitive.polynomial
