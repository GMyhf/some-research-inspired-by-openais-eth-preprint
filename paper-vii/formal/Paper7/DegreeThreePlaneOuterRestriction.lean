import Paper7.DegreeThreePlaneOuterTrace
import Paper7.DegreeThreePlaneMeshShift

/-! Named drawings restrict to a vertex/edge injection preserving the
two ends. This also transports the private bends along a graph naming. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing
open Mesh
variable {V E W F:Type} {G:Graph V E} {H:Graph W F}
private def transport {A B:Type} (f:A↪B) (n:B→ℕ):(Σa,Fin (n (f a)))↪(Σb,Fin (n b)) where
  toFun i:=⟨f i.1,i.2⟩
  inj':=by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    have e:a=b:=f.injective (congrArg Sigma.fst h);subst b
    exact Sigma.ext rfl (Sigma.mk.inj h).2

def Drawing.restrict (D:Drawing H) (v:V↪W) (e:E↪F) (left:∀x,H.src (e x)=v (G.src x))
    (right:∀x,H.dst (e x)=v (G.dst x)):Drawing G:=by
  let b:=fun i=>D.bends (e i)
  let nodes:Node V b↪Node W D.bends:=v.sumMap (transport e D.bends)
  let arcs:Arc b↪Arc D.bends:=transport e (fun j=>D.bends j+1)
  let mesh:=Layout.drawing D
  apply Trace.drawing (A:=mesh)
  refine ⟨b,D.pos∘nodes,D.unique_.comp nodes.injective,fun w=>⟨_,rfl⟩,arcs,?_⟩
  rintro ⟨x,i⟩;left;constructor
  · change D.pos (start H D.bends ⟨e x,i⟩)=D.pos (nodes (start G b ⟨x,i⟩))
    apply congrArg D.pos
    refine Fin.cases ?_ (fun j=>?_) i
    · exact congrArg Sum.inl (left x)
    · rfl
  · change D.pos (stop H D.bends ⟨e x,i⟩)=D.pos (nodes (stop G b ⟨x,i⟩))
    apply congrArg D.pos
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [stop,b,Fin.lastCases_last];exact congrArg Sum.inl (right x)
    · simp only [stop,Fin.lastCases_castSucc];rfl
end Paper7.DegreeThreeHamiltonian.PlaneDrawing
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Drawing.restrict
