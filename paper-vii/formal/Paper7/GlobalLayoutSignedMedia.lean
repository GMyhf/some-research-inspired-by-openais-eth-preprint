import Paper7.GlobalLayoutSignedNativeWords
import Paper7.GlobalLayoutCNFScalar
/-! Unsigned postprocessing of the original native complete numerical reply. -/
noncomputable section
namespace Paper7.GlobalLayout.SignedMedia
open SignedSource CNFPorts NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeValueOracle
open NativeDfsLeaf NativeDfsLeaf.RingFiles NativeBinary WordClass.Advice
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeNetwork NativeOrder
attribute [local irreducible] GlobalParityCompleteHost.form GlobalParityCompleteHost.encoded GlobalParitySignedHost.raw PermissionDiagonalOrder.total
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted

set_option maxHeartbeats 85000
theorem decoder:Prints paired target:=by
  have src:Prints paired (fun j=>(CNFDirect.problem (pad j)).source):=(copy paired).first.then_ prep
  have back:Prints paired (fun j=>(CNFDirect.problem (pad j)).answer):=
    (recovered.both src).then_ (Direct.Problem.exported.reindex (fun j=>CNFDirect.problem (pad j)))
  have bits:Prints paired (fun j=>List.ofFn (WordClass.Advice.digits (CNFLocal.precision (pad j)) (count_ j))):=by
    apply back.congr;intro j
    have eq:CNFContraction.Ordinary (seed (CNFDirect.problem (pad j))) (count_ j):=by
      unfold CNFContraction.Ordinary;rw [CNFContraction.seedValue]
      exact (CNFContraction.counted (pad j) _).trans
        (congrArg (fun n:ℕ=>(n:Integral (CNFGraph.all_ (pad j)) 1)) (preserved j))
    rw [scalar (pad j) (count_ j) eq,encode_cast,low_digits];rfl
  exact bits.then_ (WordClass.Advice.canonical _ _ (fun _=>Nat.succ_pos _) count_room)
end Paper7.GlobalLayout.SignedMedia
#print axioms Paper7.GlobalLayout.SignedMedia.decoder
