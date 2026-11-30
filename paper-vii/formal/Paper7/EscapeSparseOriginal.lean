import Paper7.EscapeSparseValue

/-! Read and write the original grid instance in one declared coordinate
presentation, allowing the dimension, precision, graph, and presentation to
vary along the indexed family of physical files. -/
noncomputable section
namespace Paper7.EscapeSparse
open NativeDfsControl.Files (Computes)
open Multiply (block)
open scoped BigOperators Classical

variable {I:Type} (q:I→Data) (A:I→Type) [∀i,CommRing (A i)] [∀i,Algebra (FinitePrecision.Word (q i).w) (A i)]
    (b:∀i,Module.Basis (Fin (q i).d) (FinitePrecision.Word (q i).w) (A i))
    (x:∀i,Fin (q i).graph.n×Fin (q i).graph.n→A i)
    (u:∀i,(q i).Represents (b i) (q i).one (1:A i))
    (T:∀t i j k,((q t).T (Multiply.address k i j):FinitePrecision.Word (q t).w)=MainSupplied.constants (b t) i j k)
    (X:∀i j,(q i).Represents (b i) ((q i).weight j) (x i (finProdFinEquiv.symm j)))
    (index:∀i,PermanentEncoding.Edge (q i).graph.edge→ℕ)
    (sum:∀i,(∑e,index i e)≤(q i).graph.n) (zero_:∀i e,index i e=0→x i e.val=0)

include u T X sum zero_ in
theorem extension_bytes:Computes (fun i=>(q i).raw) (fun i=>block (q i).w
    (fun j=>((b i).repr (HamiltonianPolynomial.polynomial (q i).graph.edge (x i)) j).val)):=by
  apply (Data.ordinary.reindex q).congr
  intro i
  have support:=(SparseHamiltonian.support_from_indices _ (index i) (zero_ i)).trans (sum i)
  have value:=(q i).original (b i) (x i) (u i) (X i) (T i) support
  apply (block_equal ..).mpr
  intro j;simp only [Int.cast_natCast,ZMod.natCast_zmod_val];exact value j

end Paper7.EscapeSparse
#print axioms Paper7.EscapeSparse.extension_bytes
