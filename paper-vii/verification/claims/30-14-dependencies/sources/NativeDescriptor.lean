import Paper7.NativeDfsRootDirectFile

/-! The first actual local preprocessing stage: strip the two standard
physical pair tags without decoding and regenerating signed source bits.
All four fields survive; this does not yet parse the CNF's inner records. -/
noncomputable section
namespace Paper7.DiagonalCompose.LocalDescriptor
open NativeDfsControl.Files NativeDfsActive.Direct

def request (raw cert name ports : List Bool) : List Bool :=
  pair (pair raw cert) (pair name ports)
def separated (raw cert name ports : List Bool) : List Bool :=
  pair raw (pair cert (pair name ports))

theorem physical_separation {A : Type u} (raw cert name ports : A → List Bool) :
    Prints (fun i => request (raw i) (cert i) (name i) (ports i))
      (fun i => separated (raw i) (cert i) (name i) (ports i)) := by
  let src := fun i => request (raw i) (cert i) (name i) (ports i)
  let all := copy src
  exact all.first.first.both (all.first.second.both all.second)

/-- Reindex the very same fixed separator onto the real ordered-star
backend request. Only the byte identity of the descriptor is stipulated. -/
theorem original_descriptor {A : Type u} (h : A→Problem)
    (i : (a : A) → Fin ((h a).g.V+(h a).g.H)) (raw cert ports : A→List Bool)
    (descriptor : ∀a, (h a).g.descriptor = pair (raw a) (cert a)) :
    Prints (fun a=>(h a).ask (i a) (ports a))
      (fun a=>separated (raw a) (cert a) (CircuitEncoding.Code.field (h a).g.width (i a).val) (ports a)) := by
  let name := fun a=>CircuitEncoding.Code.field (h a).g.width (i a).val
  have proof := physical_separation raw cert name ports
  have source : (fun a=>(h a).ask (i a) (ports a)) =
      (fun a=>request (raw a) (cert a) (name a) (ports a)) := by
    funext a
    unfold Problem.ask request
    rw [descriptor a]
  rw [source]
  exact proof

#print axioms physical_separation
#print axioms original_descriptor
end Paper7.DiagonalCompose.LocalDescriptor
