import Paper7.NormalBarrierBinaryPathDigits
import Paper7.NormalBarrierJetRestore

/-! At precision and truncation one, the historical word of a binary
scalar consists of exactly its one little-endian coefficient. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.Scalar
open NativeDfsLeaf MainReconstruction QuadraticVerifier
def jet:StatePath.Bit→+*Jet (FinitePrecision.Word 1) 1:=(takeJet 1).comp Polynomial.C
theorem read (x:StatePath.Bit):readJet 1 0 (jet x)=x:=by
  change readJet 1 0 (takeJet 1 (Polynomial.C x))=x
  rw [read_take];simp
theorem restore (x:StatePath.Bit):RootWord.input 1 1 (fun _=>x)=jet x:=by
  apply JetRestore.from_cells;intro j;fin_cases j;exact (read x).symm
theorem encoded (x:StatePath.Bit):NativeBinary.encode 1 x=[RankReduction.Tape.bit x]:=by
  rcases field_zero_or_one x with h|h <;>rw [h] <;>decide
end Paper7.NormalBarrier.BinaryPath.Scalar
#print axioms Paper7.NormalBarrier.BinaryPath.Scalar.encoded
