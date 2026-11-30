import Paper7.NativeDfsPacketTranspose
import Paper7.NativeGraphOriginalCoordinate

/-! The deterministic leaf's complete public file is generated from
the same original ordered bipartite edges, signs, monic polynomial,
argument and one address. Row and column dimensions are measured. -/
noncomputable section
namespace Paper7.NativeDfsPacket.Graph
open NativePhysicalSlots NativePhysicalSlots.File NativePhysicalSlots.Packing NativeGraphLabels NativeGraphMeasure NativeGraphQuery
open NativeBinary ModeLabels SelectedRows NativePackets NativePacketPublicSource FinitePrecision
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Polynomial
open scoped Polynomial

theorem source_file:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A b:ℕ,PrintsWithin D o f (fun n=>A*(n+1)^b) ∧
    ∀(f₀:TruncatedProbeMenu.Base[X]) (hm:f₀.Monic) {n:ℕ} (deg:f₀.natDegree=n+1)
    {w ell a E V B K:ℕ} (arg:NativeWords.Word (NativeOrder.Coeff f₀ ell) w) (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool)
    (p:Fin (packets (graphTag x y a))) (d:Fin a) (g:Fin 64) (β:Address (symbols (labels (graphTag x y a)) d) d.val K)
    (t:Word (a+1)),W a≤E+1 → packets (graphTag x y a)≤3*E → 2^a≤E+1 →
    let tag:=graphTag x y a;let e:=placement tag;let z:=labels tag;let P:=fromEdges e;let s:=symbols z d;let L:=P.tile s d.val
    let pre:=publicFile f₀ hm deg L s β p g (P.order s d.val p g) (inputBits e z p d g Y X) arg w.size 5
    f (NativeGraphQuery.original f₀ hm deg arg x y Y X p d g β t 0 0)=RawFamily.binarySource (by decide:17≤252) (actual P s w ell n d.val K t p g) pre:=by
  obtain ⟨D,o,F,A,b,step0,original_⟩:=NativeGraphQuery.physical_source
  obtain ⟨Q,q,G,J,h,step1,compiled⟩:=graph_printed
  obtain ⟨Z,z,T,K,d,step2,bytes⟩:=Transpose.ordinary
  obtain ⟨C₁,e₁,first⟩:=NativeGraphProgram.composed step0 step1
  obtain ⟨C,e,full⟩:=NativeGraphProgram.composed first step2
  refine ⟨call (call D o Q) (Preparation.slot o q) Z,Preparation.slot (Preparation.slot o q) z,T∘G∘F,C,e,full,?_⟩
  intro f₀ hm n deg w ell a E V B K arg x y Y X p d g β t bound density grid
  let tag:=graphTag x y a;let edges:=placement tag;let labs:=labels tag;let P:=fromEdges edges;let s:=symbols labs d;let L:=P.tile s d.val
  let inp:=NativeGraphQuery.original f₀ hm deg arg x y Y X p d g β t 0 0
  let req:=graphSource f₀ hm deg arg edges Y X labs p d g β t 0 0
  let v:=actual P s w ell n d.val K t p g
  let pre:=publicFile f₀ hm deg L s β p g (P.order s d.val p g) (inputBits edges labs p d g Y X) arg w.size 5
  have h₀:F inp=req:=original_ f₀ hm deg arg x y Y X p d g β t 0 0 bound density
  have h₁:G req=NativeBoolean.ParameterStream.binarySource (by decide) (NativePacketThreshold.values v 0 0) pre:=
    compiled f₀ hm deg arg edges Y X labs p d g β t 0 0 grid
  exact (congrArg (T∘G) h₀).trans ((congrArg T h₁).trans (bytes v 0 0 pre))

end Paper7.NativeDfsPacket.Graph
#print axioms Paper7.NativeDfsPacket.Graph.source_file
