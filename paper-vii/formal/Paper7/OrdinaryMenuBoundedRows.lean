import Paper7.OrdinaryMenuProbeWriter

/-! Reindex the ordinary printer for a complete vertex record to the
bounded-source inputs on which its true port limit is known. -/
namespace Paper7.OrdinaryMenuProbe.Vertex
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
attribute [local irreducible] Prints Computes
theorem record_under {X Y:Type} (s:X→Files.Word) (v:X→OrdinaryMenuProbe.Vertex) (f:Y→X) (δ:ℕ)
    (limited:∀y,(v (f y)).k≤δ) (counts:Num s (fun x=>(v x).k))
    (names:Num (Vertex.portSrc s v) (fun p:Vertex.Port v=>((v p.1).ids p.2).val))
    (cells:Prints (Vertex.spinSrc s) (fun p=>(v p.1).value p.2)):
    Prints (s∘f) (fun y=>(v (f y)).spec):=
  Vertex.record_from (s∘f) (v∘f) δ limited (counts.reindex f)
    (names.reindex (fun p:Vertex.Port (v∘f)=>(⟨f p.1,p.2⟩:Vertex.Port v)))
    (cells.reindex (fun p:Y×Files.Word=>(f p.1,p.2)))

#print axioms record_under
end Paper7.OrdinaryMenuProbe.Vertex
