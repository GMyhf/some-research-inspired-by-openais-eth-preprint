import Paper7.CircuitBlocksD2RecursiveHeights

/-! Relate both actual raw D2 presentations to the original edge count,
bit budget and explicit graph/local description. Every original vertex has
a description slot, including isolated scalar entries. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork.BareGraph
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators

def description (g:Data) (archive:Word):ℕ:=g.V+g.H+g.raw.length+archive.length
theorem residue_source_size (B:ℕ) (g:Data) (archive:Word):
    (Batch.Measured.bare (container B g archive)).length≤32*(g.E+B+description g archive+1):=by
  unfold Batch.Measured.bare Fields.bits
  rw [List.length_ofFn]
  change (Batch.original B g.E g.V g.H (Files.pair g.raw archive)).1≤_
  rw [Batch.original_length,NativeDfsLeaf.Product.pair_size]
  unfold description;omega

namespace Heights
theorem height_fields_length (bs:Fin n→ℕ):(fields bs).length=(∑i,bs i)+n:=by
  induction n with
  | zero=>simp [fields]
  | succ n ih=>
    rw [fields,List.length_append,List.length_cons,ih,Fin.sum_univ_succ]
    simp only [tally,List.length_replicate];omega
theorem dimensions_length (j:Given):(tuple (params_ j)).length=2*(j.g.E+j.g.V+j.g.H)+3:=by
  change (Files.pair (tally j.g.E) (Files.pair (tally j.g.V) (Files.pair (tally j.g.H) []))).length=_
  simp only [NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,List.length_nil];omega
theorem height_source_size (j:Given):
    (source j).length≤16*(j.g.E+budget j+description j.g j.archive+1):=by
  unfold source
  simp only [NativeDfsLeaf.Product.pair_size,dimensions_length,height_fields_length]
  unfold description budget;omega
end Heights
end Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.residue_source_size
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Heights.height_source_size

