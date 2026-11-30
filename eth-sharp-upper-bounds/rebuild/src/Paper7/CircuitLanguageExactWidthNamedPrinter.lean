import Paper7.CircuitLanguageExactWidthNamedBytesRun

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
open Relativized NativeBoolean WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
open ReductionLanguages CircuitEncoding.Code

def parameter:Term 1:=.var 0

theorem whole_file {X : Type} (F : Family 1) (o : FamilyFile.Selection 1)
    (src : X→Input) (dst : X→List Bool) (legal : X→Prop)
    (correct : ∀z,legal z→FamilyFile.original F o (src z)=dst z):
    ∃P : Decider,∃port : Fin P.k,∃K d : ℕ,∀z,legal z→Decoder.At P port (src z) (Fields.word (dst z)) (K*((src z).1+1)^d):=by
  obtain ⟨K,d,printed⟩:=FamilyFile.files F o
  refine ⟨FamilyFile.transducer F o,FamilyFile.output F o,K,d,?_⟩
  intro z hz
  have bytes:=printed (src z)
  dsimp only at bytes;rw [correct z hz] at bytes;exact bytes

theorem translator:∃P : Decider,∃o : Fin P.k,∃K e : ℕ,∀D : Description,Valid (base D.inputs) D.body→
    Decoder.At P o (BinaryCode.query D) (Fields.word (write (expanded D))) (K*(fileLength D+1)^e):=by
  apply whole_file (family parameter) (output parameter) BinaryCode.query (fun D=>CircuitEncoding.Code.write (expanded D))
    (fun D=>Valid (base D.inputs) D.body)
  intro D ok
  change FamilyFile.result (family parameter) (output parameter) (fun _=>fileLength D) (raw D)=CircuitEncoding.Code.write (expanded D)
  exact printed_bytes D parameter (fun _=>fileLength D) rfl ok

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.Named.translator

