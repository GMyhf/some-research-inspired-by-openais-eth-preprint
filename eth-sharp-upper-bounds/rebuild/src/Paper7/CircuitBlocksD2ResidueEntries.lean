import Paper7.CircuitBlocksD2RootLocalProgram
import Paper7.CircuitBlocksD2GroundCoefficients

/-! The original residue-only alternative keeps q on the physical input of
the user-supplied local routine. Its genuine MSB output is measured before
the modular monomial routine runs. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Residue
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeIntegerMonomial
structure Job where
  leaf:Leaf.Job
  original:ℤ
  represents:residue leaf.z.q (NativeJetInteger.integer false leaf.magnitude)=residue leaf.z.q original

def asked (j:Job):=Leaf.requested j.leaf
def original (j:Job):=Files.pair (tally j.leaf.z.q) (Leaf.oldRequest j.leaf)
def answer (j:Job):=j.leaf.magnitude
def saved (j:Job):=Files.pair (answer j) (asked j)
def result (j:Job):=tensor (p j.leaf.z) (ell j.leaf.z) 1 j.leaf.z.q j.original

theorem residue_invariant (q:ℕ) (x y:ℤ) (same:residue q x=residue q y):exponent q x=exponent q y:=by
  simp only [exponent,same]
theorem tensor_invariant (p ell e q:ℕ) (x y:ℤ) (same:residue q x=residue q y):tensor p ell e q x=tensor p ell e q y:=by
  unfold tensor;rw [residue_invariant q x y same,same]

theorem call:Prints asked original:=by
  let ns:=fun j:Job=>localFields j.leaf.z
  have q:Prints asked (fun j=>tally j.leaf.z.q):=(copy asked).first.first.then_ (tuple_field ns 2)
  exact q.both (Leaf.request.reindex Job.leaf)
theorem produced:Prints saved result:=by
  let parser:=fun j:Job=>(⟨j.leaf.z,j.leaf.prime,j.leaf.name,j.leaf.spins,false,j.leaf.magnitude⟩:Leaf.Job)
  have old:Prints saved (fun j=>Leaf.saved (parser j)):=
    ((copy saved).first.tag false).both (copy saved).second
  exact (old.then_ (Leaf.produced.reindex parser)).congr (fun j=>tensor_invariant _ _ _ _ _ _ j.represents)
theorem ordinary (D:Decider) (o:Fin D.k):
    ∃Z:Decider,∃a:Fin Z.k,∃C d:ℕ,∀j t W,
      FileCall.Returns D o (Fields.word (original j)) (Fields.word (answer j)) t W→
      let P:=C*((asked j).length+(answer j).length+1)^d
      ∃u≤P+t,FileCall.Returns Z a (Fields.word (asked j)) (Fields.word (result j)) u (P+W):=
  callback call produced D o
end Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Residue
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.Residue.ordinary
