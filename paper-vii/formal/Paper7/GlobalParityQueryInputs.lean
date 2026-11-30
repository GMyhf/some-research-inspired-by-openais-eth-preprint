import Paper7.GlobalParityOriginalPermissionFile
import Paper7.GlobalParityBareSigns

/-! The polarity-file length is the original padded dimension squared
times its true copy-vector width. The two physical sentinel cells lie
strictly beyond all actual permission occurrences. -/
namespace Paper7.GlobalParityQueryInputs
open DefinitionalCNF PermissionRightDeclaredFile PermissionRightDeclaredFile.Instance
open GlobalParityOriginalPermissionFile GlobalParityPermissionOffsets GlobalParitySignDimensions GlobalParityPrintedPadding
open GlobalParityPermissionBits CircuitLanguages CircuitLanguages.Preparation
theorem mass_ (D K:ℕ) (h:0<K) (G:ℕ→ℕ→Bool):(word D K G).length=D*D*(K+1):=by
  unfold word;rw [grouped _ (D*(K+1)) (fun i=>grouped _ (K+1) (fun _=>segment_len _ h _) D)]
  ring
theorem measured (I:Instance):K I=copies (D I):=by
  have eq:D I=size (d I):=(parameters _).2.2.2
  rw [eq,padded];exact GlobalParityPaddedCount.original_K _
theorem length_source (I:Instance):(physical I).1=length_ (D I):=by
  let t:=d I;have eq:D I=size t:=(parameters t).2.2.2
  have pos:0<(q t)^2:=(GlobalParityPaddedCount.original_K t) ▸ PrintedWidths.positive_copies (GlobalParityPaddedCount.N t)
  change (word (size t) ((q t)^2) _).length=length_ (D I)
  rw [mass_ _ _ pos,length_,eq,padded]
theorem cell (I:Instance) (i):GlobalParityBareSigns.ram (physical I) (offset i)=paint I i:=by
  have back:=GlobalParityOriginalPermissionFile.signs I i
  rw [←Fields.word_bits (physical I)]
  exact GlobalParityBareSigns.word_cell _ _ _ back
#print axioms length_source
#print axioms cell
end Paper7.GlobalParityQueryInputs
