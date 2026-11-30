import Paper7.DegreeThreePlaneMesh
import Mathlib.Tactic.Ring

/-! Suppressing internal seam vertices preserves the closed-segment
notion of planarity. Each true edge may cross arbitrarily many panels.
Its bends remain private to that edge, and different elementary arcs
use different mesh segments. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh

variable {V E I:Type} {G:Graph V E} {A:Layout I}
structure Trace (G:Graph V E) (A:Layout I) where
  bends:E→ℕ
  pos:Node V bends→Point
  injective:Function.Injective pos
  vertex:∀v,A.vertex (pos v)
  arc:Arc bends ↪ I
  ends:∀i,(A.s (arc i)=pos (start G bends i) ∧ A.d (arc i)=pos (stop G bends i)) ∨
    (A.s (arc i)=pos (stop G bends i) ∧ A.d (arc i)=pos (start G bends i))

private theorem reverse_on {a b:Point} {p:RealPoint} (h:On a b p):On b a p:=by
  obtain ⟨t,lo,hi,hx,hy⟩:=h
  exact ⟨1-t,sub_nonneg.mpr hi,by linarith only [lo],by rw [hx];ring,by rw [hy];ring⟩

namespace Trace
private theorem on_arc (T:Trace G A) (i:Arc T.bends) (p:RealPoint)
    (h:On (T.pos (start G T.bends i)) (T.pos (stop G T.bends i)) p):On (A.s (T.arc i)) (A.d (T.arc i)) p:=by
  rcases T.ends i with ⟨a,b⟩|⟨a,b⟩ <;>rw [a,b]
  · exact h
  · exact reverse_on h
private theorem at_arc (T:Trace G A) (i:Arc T.bends) (p:RealPoint) (h:At p (A.s (T.arc i)) (A.d (T.arc i))):
    At p (T.pos (start G T.bends i)) (T.pos (stop G T.bends i)):=by
  rcases T.ends i with ⟨a,b⟩|⟨a,b⟩ <;>rw [a,b] at h
  · exact h
  · exact h.symm
private theorem incident_of_at (T:Trace G A) (i:Arc T.bends) (v:Node V T.bends)
    (h:At (real (T.pos v)) (T.pos (start G T.bends i)) (T.pos (stop G T.bends i))):incident G T.bends i v:=
  h.imp (fun e=>T.injective (real_injective e)) (fun e=>T.injective (real_injective e))

def drawing (T:Trace G A):Drawing G where
  bends:=T.bends
  pos:=T.pos
  unique_:=T.injective
  nonzero:=by
    intro i he
    have h:= (A.endpoints (T.arc i)).2.2
    rcases T.ends i with ⟨a,b⟩|⟨a,b⟩ <;>exact h (by rw [a,b,he])
  noVertex:=by
    intro i v on_
    exact T.incident_of_at i v (T.at_arc i _ (A.clear _ _ (T.vertex v) (T.on_arc i _ on_)))
  noCross:=by
    intro i j ne p h k
    obtain ⟨a,b⟩:=A.separate (T.arc i) (T.arc j) (fun e=>ne (T.arc.injective e)) p (T.on_arc i p h) (T.on_arc j p k)
    have q:=T.at_arc j p b
    rcases T.at_arc i p a with e|e
    · exact ⟨start G T.bends i,Or.inl rfl,T.incident_of_at j _ (e ▸ q),e⟩
    · exact ⟨stop G T.bends i,Or.inr rfl,T.incident_of_at j _ (e ▸ q),e⟩
end Trace
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Trace.drawing
