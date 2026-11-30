import Paper7.CircuitBlocksD2OriginalGeometry
import Paper7.NativeDfsManuscriptSize
/-! Bare D1 input carries the vertex counts, edge count, precision,
jet length, endpoints and local descriptor. The work scale and the
actual maximum incidence degree are generated inside a fixed printer. -/
noncomputable section
namespace Paper7.NativeDfsActive.History.Raw
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork NativeDfsLeaf Storage
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open CircuitBlocks.Boundary.Monomial

structure Input where
  job:Direct.Problem
  edges:0<job.g.E
  scale:job.g.s=job.g.E
  degree:job.g.delta=maximum job.g

abbrev Input.g (a:Input):=a.job.g
def Input.numbers (a:Input):Fin 5→ℕ:=![a.g.E,a.g.V,a.g.H,a.g.p,a.g.ell]
def Input.payload (a:Input):=Files.pair a.g.graph.raw a.g.descriptor
def Input.source (a:Input):=Files.pair (tuple a.numbers) a.payload

theorem degree_read (a:Input):SourceGraph.degree a.g.graph=a.g.delta:=by
  classical
  have fiber {n h:ℕ} (f:Fin n→Fin h):SourceGraph.peak f=peak f:=by
    unfold SourceGraph.peak peak;congr 1;funext i;exact (SourceGraph.fiber f i).symm
  let i:Fin a.g.E:=⟨0,a.edges⟩
  have ex:Nonempty {j:Fin a.g.E//a.g.x j=a.g.x i}:=⟨⟨i,rfl⟩⟩
  have p:0<maximum a.g:=(Fintype.card_pos_iff.mpr ex).trans_le ((lower a.g.x (a.g.x i)).trans (Nat.le_max_left ..))
  change max 1 (max (SourceGraph.peak a.g.x) (SourceGraph.peak a.g.y))=a.g.delta
  rw [fiber,fiber]
  change max 1 (maximum a.g)=a.g.delta
  rw [max_eq_right p];exact a.degree.symm

theorem field (i:Fin 5):Prints Input.source (fun a=>tally (a.numbers i)):=
  (copy Input.source).first.then_ (tuple_field Input.numbers i)

theorem graph_file:Prints Input.source (fun a=>SourceGraph.naked a.g.graph):=by
  apply Files.frame Input.source (by decide:4≤252) (fun a=>NativeGraphMeasure.values a.g.E a.g.V a.g.H 0) (fun a=>a.g.graph.raw)
  · intro i;fin_cases i
    · exact field 0
    · exact field 1
    · exact field 2
    · exact constant _ []
  · exact (copy Input.source).second.first

theorem complete:Prints Input.source (fun a=>a.job.source):=by
  have deg:=graph_file.then_ (SourceGraph.degree_file.reindex (fun a:Input=>a.g.graph))
  have f (i:Fin 7):Prints Input.source (fun a=>tally (a.g.fields i)):=by
    fin_cases i
    · exact field 0
    · exact field 1
    · exact field 2
    · exact (field 0).congr (fun a=>congrArg tally a.scale.symm)
    · exact deg.congr (fun a=>congrArg tally (degree_read a))
    · exact field 3
    · exact field 4
  exact (tuple_written _ _ f).both (copy Input.source).second

theorem short (a:Input):a.source.length≤a.job.source.length:=by
  change (Files.pair (tuple a.numbers) a.payload).length≤(Files.pair (tuple a.g.fields) a.payload).length
  rw [Product.pair_size,Product.pair_size]
  suffices h:(tuple a.numbers).length≤(tuple a.g.fields).length by omega
  change (Files.pair (tally a.g.E) (Files.pair (tally a.g.V) (Files.pair (tally a.g.H) (Files.pair (tally a.g.p) (Files.pair (tally a.g.ell) []))))).length≤
    (Files.pair (tally a.g.E) (Files.pair (tally a.g.V) (Files.pair (tally a.g.H) (Files.pair (tally a.g.s) (Files.pair (tally a.g.delta) (Files.pair (tally a.g.p) (Files.pair (tally a.g.ell) []))))))).length
  simp only [Product.pair_size];omega

end Paper7.NativeDfsActive.History.Raw
#print axioms Paper7.NativeDfsActive.History.Raw.complete
