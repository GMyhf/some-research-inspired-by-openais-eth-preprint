import Paper7.CircuitBlocksD2DegreeFile
import Paper7.CircuitBlocksD2PrimeRequests
import Paper7.NativeDfsFrameEnvelope
import Paper7.NativeDfsRawParameterFields
import Paper7.QuantumRawPayloadRest

/-! Convert the physical D2 request to the original seven-field D1 grammar.
Every incidence is read from the compact edge file. Parallel edges each count
once; isolated positions and empty sides remain part of the original geometry. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
open NativeDfsActive NativeDfsNetwork.BareGraph NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure Task where
  g:Data
  q:ℕ
  archive:Word

def numbers (z:Task):=Batch.numbers z.g.E z.g.V z.g.H z.q
def content (z:Task):=Files.pair z.g.raw z.archive
def source (z:Task):=Fields.bits (Batch.source z.g.E z.g.V z.g.H z.q (content z))
def p (z:Task):=z.g.E+1
def ell (z:Task):=1+(z.g.V+z.g.H)*(z.q-2)
def localFields (z:Task):Fin 3→ℕ:=![p z,ell z,z.q]
def localDescriptor (z:Task):=Files.pair (tuple (localFields z)) z.archive
def graph (z:Task):OriginalGraph:=
  ⟨z.g.E,z.g.V,z.g.H,z.g.x,z.g.y,z.g.Y,z.g.X,max 1 z.g.E,degree z.g,p z,ell z,localDescriptor z⟩

theorem actual_field (i:Fin 6):Prints source (fun z=>tally (numbers z i)):=
  raw_field numbers content (by decide) i

theorem original_payload:Prints source content:=QuantumRawPayload.whole (by decide:6≤252) numbers content

theorem measured_source:Prints source (naked∘Task.g):=by
  apply Files.frame source (by decide:4≤252) (fun z=>NativeGraphMeasure.values z.g.E z.g.V z.g.H 0) (fun z=>z.g.raw)
  · intro j;fin_cases j
    · exact actual_field 0
    · exact actual_field 1
    · exact actual_field 2
    · exact constant _ []
  · exact original_payload.first

theorem normalized_degree:Prints source (fun z=>tally (degree z.g)):=
  measured_source.then_ (degree_file.reindex Task.g)

theorem scale_file:Prints source (fun z=>tally (max 1 z.g.E)):=by
  let t:Term 6:=(Term.var 0).plus ((Term.constant 1).minus (.var 0))
  apply (rawTerm (by decide:6≤252) numbers content t).congr
  intro z;apply congrArg tally;change z.g.E+(1-z.g.E)=max 1 z.g.E;omega

theorem descriptor_file:Prints source localDescriptor:=by
  have args (i:Fin 3):Prints source (fun z=>tally (localFields z i)):=by
    fin_cases i
    · exact actual_field 4
    · exact actual_field 5
    · exact actual_field 3
  exact (tuple_written _ _ args).both original_payload.second

theorem original:Prints source (OriginalGraph.source∘graph):=by
  have args (i:Fin 7):Prints source (fun z=>tally ((graph z).fields i)):=by
    fin_cases i
    · exact actual_field 0
    · exact actual_field 1
    · exact actual_field 2
    · exact scale_file
    · exact normalized_degree
    · exact actual_field 4
    · exact actual_field 5
  exact (tuple_written _ _ args).both (original_payload.first.both descriptor_file)

theorem fiber (f:Fin n→Fin h) (i:Fin h):Fintype.card {j:Fin n//f j=i}=freq f i.val:=by
  rw [Fintype.card_subtype,freq]
  congr 1
  ext j;simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fin.val_inj]

theorem root_bounds (z:Task):History.RootBounds (graph z) 1:=by
  have h:degree z.g≤NativePhysicalSlots.Packing.degree (max 1 z.g.E) (degree z.g):=Nat.le_max_left .. 
  refine ⟨(room z.g).1,(room z.g).2,Nat.zero_lt_succ _,by change 0<1+_;omega,?_,?_,?_⟩
  · change z.g.E≤1*(max 1 z.g.E);rw [Nat.one_mul];exact Nat.le_max_right ..
  · intro i;rw [fiber];exact (extent z.g.x i).trans ((Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)).trans h)
  · intro i;rw [fiber];exact (extent z.g.y i).trans ((Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)).trans h)

end Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.original
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.root_bounds
