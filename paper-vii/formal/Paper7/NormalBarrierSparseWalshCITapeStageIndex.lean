import Paper7.NormalBarrierSparseWalshCITapeMarkedRows

/-! Specialize a verified physical stage to an indexed configuration.
The executable and its measured clock are preserved verbatim. -/
namespace Paper7.NormalBarrier.SparseWalshCI.LinearPipeline
open NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
theorem specialize {α β:Type} {s x y:α→Word} {a b c:β→Word} (h:Stage s x y) (f:β→α)
    (src:∀v,s (f v)=a v) (inp:∀v,x (f v)=b v) (out:∀v,y (f v)=c v):Stage a b c := by
  obtain ⟨D,o,A,e,g⟩:=h
  refine ⟨D,o,A,e,?_⟩;intro v;rw [←src v,←inp v,←out v];exact g (f v)
theorem compactIndex {α β:Type} {s:α→Word} {xs:α→List Word} (h:MarkedRows.compact s xs) (f:β→α):
    MarkedRows.compact (s∘f) (xs∘f):=by
  obtain ⟨A,e,g⟩:=h;exact ⟨A,e,fun v=>g (f v)⟩
end Paper7.NormalBarrier.SparseWalshCI.LinearPipeline
#print axioms Paper7.NormalBarrier.SparseWalshCI.LinearPipeline.specialize

