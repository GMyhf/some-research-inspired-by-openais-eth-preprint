import Paper7.DegreeThreeRegularPolynomial
import Paper7.DegreeThreeRegularAtlas
import Paper7.DegreeThreePlaneComplete

/-! Parsimonious ordinary counting completeness on actual Boolean
matrices of planar, exactly three-regular directed graphs. The
two separate directed valences are bounded by two on each vertex. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Regular.Matrix
open PlaneDrawing PlaneDrawing.Numeric PlaneDrawing.RegularPlacement PlaneDrawing.MatrixDrawing
  PlaneCross NativeDfsControl NativeDfsControl.Files NativeValueOracle CircuitLanguages CircuitLanguages.Preparation
  ReductionLanguages PermissionBridgeOrdinary
open scoped Classical
def host (p:Inp):SharpMembership.Host:=⟨output p,Nat.succ_pos _⟩
def admissible (z:SharpMembership.Host):Prop:=6≤z.graph.n ∧ (∀v,z.graph.edge v v=false) ∧
  (∀v,PermissionPureVertices.degree (MatrixArcs.arcs z.graph) v=3 ∧ Nat.card (Out (graph z.graph) v)≤2 ∧
    Nat.card (In_ (graph z.graph) v)≤2) ∧ Planar (graph z.graph)
theorem original_table (p:Inp) (live:p.T.Live) (hm:0<p.m):admissible (host p) ∧ Nonempty (p.T.Models≃(host p).Cycles):=by
  let P:Located p.T:=RegularPlacement.complete p.T live
  let M:=model p P;let X:=Fan.graph (W p).G (pins P)
  have simple_:Function.Injective (fun e=>(X.src e,X.dst e)):=Fan.simple _ _ (Occurrence.simple p.T live)
  have loop:X.Loopless:=Fan.loopless _ _ (Regular.original p.T).loop
  have zero:=M.graph_loopless loop;have exact_:=M.degree simple_ (degrees P)
  have both:=M.through simple_ (Fan.through _ _ (Regular.original p.T).through)
  have card:=MatrixDrawing.large p.T hm
  refine ⟨⟨?_,M.no_loop loop,?_,⟨M.drawing simple_ (RegularPlacement.fan P live hm)⟩⟩,?_⟩
  · change 6≤(Numeric.result p.T).N+1;omega
  · intro v;have sides_:=directed _ zero v (both v) (exact_ v).le
    exact ⟨(Numbering.true_degree _ zero v).trans (exact_ v),sides_⟩
  · exact ⟨(Occurrence.original p.T).trans (((W p).G.simple_equiv (Occurrence.simple p.T live)).trans ((Fan.cycles (chain P)).trans M.selections))⟩
theorem rows (D:Verifier) (k d:ℕ) (x:Input):0<(ExactVerifier.target D k d x).m:=by
  unfold ExactVerifier.target
  split <;>change 0<ExactGate.clauses _ _ <;>unfold ExactGate.clauses <;>omega
theorem source_witnesses (D:Verifier) (k d:ℕ) (x:Input):
    Nonempty (ExactVerifier.Witness D k d x≃(host (ExactVerifier.target D k d x)).Cycles):=by
  obtain ⟨cycles⟩:=(original_table _ (ExactVerifier.live D k d x) (rows D k d x)).2
  exact ⟨(ExactVerifier.models D k d x).trans cycles⟩
theorem parsimonious {f:Input→ℕ} (hf:SharpP f):
    ∃a:Input→SharpMembership.Host,Prints Fields.bits (fun x=>(a x).raw) ∧
      ∀x,admissible (a x) ∧ Nat.card (a x).Cycles=f x:=by
  obtain ⟨D,k,d,computes⟩:=hf;let table:=ExactVerifier.target D k d
  refine ⟨fun x=>host (table x),(ExactVerifier.original D k d).then_ ((Capped.totalize physical).reindex table),?_⟩
  intro x
  obtain ⟨good,⟨eq⟩⟩:=original_table (table x) (ExactVerifier.live D k d x) (rows D k d x)
  exact ⟨good,(Nat.card_congr eq).symm.trans ((ExactVerifier.counted D k d x).trans (computes x).symm)⟩
theorem complete:∃F:Input→ℕ,SharpP F ∧
    (∀z:SharpMembership.Host,F (Fields.word z.raw)=Nat.card z.Cycles) ∧
    ∀f:Input→ℕ,SharpP f→∃a:Input→SharpMembership.Host,Prints Fields.bits (fun x=>(a x).raw) ∧
      ∀x,admissible (a x) ∧ F (Fields.word (a x).raw)=f x:=by
  obtain ⟨F,member,evaluate⟩:=SharpMembership.original
  refine ⟨F,member,evaluate,?_⟩;intro f hf;obtain ⟨a,paid,yes⟩:=parsimonious hf
  exact ⟨a,paid,fun x=>⟨(yes x).1,(evaluate _).trans (yes x).2⟩⟩
end Paper7.DegreeThreeHamiltonian.Regular.Matrix
#print axioms Paper7.DegreeThreeHamiltonian.Regular.Matrix.source_witnesses
#print axioms Paper7.DegreeThreeHamiltonian.Regular.Matrix.complete
#print axioms Paper7.DegreeThreeHamiltonian.Regular.Matrix.integral_polynomial
#print axioms Paper7.DegreeThreeHamiltonian.Regular.Matrix.written_units
