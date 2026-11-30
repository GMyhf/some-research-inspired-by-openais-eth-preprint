import Paper7.RegionDeploymentKeys
import Paper7.CircuitBlocksD2OriginalAlgorithms
import Paper7.NativeDfsParameterTuple
import Paper7.NativeDfsLeafMaskFile
/-! Explicit topologically ordered region descriptors and the single
ordinary D2 request for one actual interface row. The program retains
the original region list, current port bits and the actual predecessor
file; no table entries are supplied at initialization. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork.BareGraph NativeDfsLeaf
open CircuitBlocks.Boundary.Monomial CircuitBlocks.Boundary.Monomial.SourceGraph

def records:List Word→Word
  | []=>[]
  | a::xs=>pair a (records xs)

structure Region where
  ports:ℕ
  budget:ℕ
  localBits:ℕ
  graph:Data
  successors:List ℕ
  program:Word

def Region.params (r:Region):Fin 6→ℕ:=![r.ports,r.budget,r.localBits,r.graph.E,r.graph.V,r.graph.H]
def Region.file (r:Region):Word:=pair (tuple r.params) (pair r.graph.raw (pair (records (r.successors.map tally)) r.program))
structure Source where
  publicData:Word
  rows:List Region
def Source.original (x:Source):Word:=pair x.publicData (records (x.rows.map Region.file))
def Source.limit (x:Source):ℕ:=x.original.length+2

def tailFile (rows:List Region):Word:=records (rows.map Region.file)
theorem tail_cons (r:Region) (xs:List Region):tailFile (r::xs)=pair r.file (tailFile xs):=rfl

structure Row where
  U:ℕ
  origin:Word
  name:ℕ
  region:Region
  later:List Region
  address:Word
  table_:Sheet U

def Row.state (r:Row):Word:=pair (pair (tally r.U) r.origin)
  (pair (tally r.name) (pair (tailFile (r.region::r.later)) (pair r.address (bank r.table_))))
def Row.localContext (r:Row):Word:=pair r.origin (pair (tally r.name) (pair r.region.file r.address))
def Row.archive (r:Row):Word:=pair r.localContext (pair (tally r.U) (bank r.table_))
def Row.request (r:Row):Word:=Batch.Measured.bare (container r.region.budget r.region.graph r.archive)

namespace Row
theorem region_file:Prints state (fun r=>r.region.file):=(copy state).second.second.first.first
theorem field (j:Fin 6):Prints state (fun r=>tally (r.region.params j)):=
  region_file.first.then_ (tuple_field (fun r:Row=>r.region.params) j)
theorem prior:Prints state (fun r=>bank r.table_):=(copy state).second.second.second.second
theorem addr:Prints state address:=(copy state).second.second.second.first
theorem limit:Prints state (fun r=>tally r.U):=(copy state).first.first
theorem index_:Prints state (fun r=>tally r.name):=(copy state).second.first
theorem context_file:Prints state localContext:=(copy state).first.second.both (index_.both (region_file.both addr))
theorem archived:Prints state archive:=context_file.both (limit.both prior)

theorem requested:Prints state request:=by
  let g:=fun r:Row=>r.region.graph
  let data:=fun r:Row=>container r.region.budget (g r) r.archive
  have raw:Prints state (fun r=>(data r).raw):=region_file.second.first.both archived
  apply Files.frame state (by decide:5≤252) (fun r=>Batch.Measured.params_ (data r)) _ _ raw
  intro i;fin_cases i
  · exact field 1
  · exact field 3
  · exact field 4
  · exact field 5
  · exact raw.length_

end Row

theorem tuple_charge (v:Fin n→ℕ) (j:Fin n):v j≤(tuple v).length:=by
  induction n with
  | zero=>exact j.elim0
  | succ n ih=>
    change v j≤(pair (tally (v 0)) (tuple (v∘Fin.succ))).length
    rw [Product.pair_size];simp only [tally,List.length_replicate]
    refine Fin.cases (by omega) (fun i=>?_) j
    have tail:=ih (v∘Fin.succ) i;change v i.succ≤_ at tail;omega

theorem row_charge (r:Region) (i:Fin 6):r.params i≤r.file.length:=by
  have prior:=tuple_charge r.params i;rw [Region.file,Product.pair_size];omega

theorem member_charge (z:Word) (s:List Word) (hz:z∈s):z.length≤(records s).length:=by
  induction s with
  | nil=>simp at hz
  | cons a xs ih=>
    rw [records,Product.pair_size]
    rcases List.mem_cons.mp hz with rfl|tail
    · omega
    · exact (ih tail).trans (by omega)

theorem Source.extent (x:Source) (r:Region) (hr:r∈x.rows):
    r.file.length≤x.limit ∧ x.rows.length≤x.limit ∧ x.original.length≤x.limit:=by
  have size_:=member_charge r.file _ (List.mem_map.mpr ⟨r,hr,rfl⟩:r.file∈x.rows.map Region.file)
  have count (s:List Word):s.length≤(records s).length:=by
    induction s with
    | nil=>rfl
    | cons a xs ih=>rw [List.length_cons,records,Product.pair_size];omega
  have lens:=count (x.rows.map Region.file);rw [List.length_map] at lens
  unfold Source.limit Source.original;rw [Product.pair_size];omega

end Paper7.RegionHierarchy.Deployment
#print axioms Paper7.RegionHierarchy.Deployment.Row.requested
