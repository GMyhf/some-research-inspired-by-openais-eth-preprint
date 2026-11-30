import Paper7.CircuitOracleTaggedScan
import Paper7.CircuitOracleUnaryUnique
import Paper7.CircuitOracleRawWitness

/-! One fixed linear-time oracle verifier inserts the self-delimiting
power tag into the raw row while reading the given ordinary binary
input/witness pair. No bounded witness address list is preloaded. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.Tagged
open Counter

def marker (tag : Word) : Word := false::List.replicate tag.length true

def piece (tag : Word) : Piece 0 :=
  ((((Piece.write (marker tag)).thenDo (.ofCode (copy id))).thenDo (.ofCode skip)).thenDo
    (.write (false::tag))).thenDo (.ofCode (copy (fun _ => true)))

def pairWord (x y : Word) := Fields.unary x.length++(x++y)
def bound (tag x y : Word) := 2*x.length+y.length+2*tag.length+12

theorem run (tag x y : Word) (A : Word→Bool) :
    let M := (piece tag).ask
    let input := Fields.word (pairWord x y)
    ∃t≤bound tag x y,let C := M.execute A 0 (M.initial input) t
      M.command C=.halt ∧ M.readout C=A (raw (tag++x) y) := by
  let q := Fields.word (pairWord x y)
  let ones := List.replicate x.length true
  let initialOut := marker tag
  let measured := initialOut++ones
  let seen := ones++[false]
  let named := measured++(false::tag)
  have len : ones.length=x.length := List.length_replicate
  have seenLen : seen.length=x.length+1 := by simp [seen,len]
  have L : Runs (.write (marker tag)) q A Data.empty (dataAt 0 initialOut) ((marker tag).length+1) := by
    convert run_write (marker tag) q A (Data.empty : Data 0) using 1
    change (⟨0,Fin.elim0,marker tag⟩:Data 0)=⟨0,fun _ => 0,marker tag⟩
    congr 1
    funext i
    exact Fin.elim0 i
  have I : Runs (.ofCode (copy id)) q A (dataAt 0 initialOut) (dataAt x.length measured) x.length := by
    have h := interval [] ones (false::(x++y)) initialOut id A (by
      intro b member
      exact (List.eq_of_mem_replicate member))
    have last := end_false ones (x++y) measured
    refine ⟨(0:Fin 1),x.length,le_rfl,?_,?_⟩
    · simpa [q,pairWord,Fields.unary,measured,ones,List.append_assoc] using h
    · simpa [q,pairWord,Fields.unary,ones,List.append_assoc] using last
  have skipDone := skipped q A x.length measured
  have textDone : Runs (.write (false::tag)) q A (dataAt (x.length+1) measured)
      (dataAt (x.length+1) named) ((false::tag).length+1) := run_write _ _ _ _
  have suffixDone : Runs (.ofCode (copy (fun _ => true))) q A (dataAt (x.length+1) named)
      (dataAt (seen.length+(x++y).length) (named++(x++y))) (x++y).length := by
    have h := interval seen (x++y) [] named (fun _ => true) A (by simp)
    have last := end_blank (seen++(x++y)) (named++(x++y)) (fun _ => true)
    refine ⟨(0:Fin 1),(x++y).length,le_rfl,?_,?_⟩
    · simpa only [seenLen,List.append_nil] using h
    · simpa only [List.length_append] using last
  have combined := run_join (run_join (run_join (run_join L I) skipDone) textDone) suffixDone
  obtain ⟨t,le,halt,answer⟩ := ask_run combined
  refine ⟨t,?_,halt,answer.trans (congrArg A ?_)⟩
  · simp only [marker,List.length_cons,List.length_replicate,List.length_append,bound] at le ⊢
    omega
  · change named++(x++y)=raw (tag++x) y
    simp only [named,measured,initialOut,marker,ones,raw,header,Fields.unary,List.length_append,
      List.replicate_add tag.length x.length,List.cons_append,List.append_assoc,List.nil_append]

set_option maxHeartbeats 1100000 in
theorem presented (tag : Word) (x : ReductionLanguages.Input) (y : Fin w→Bool) (A : Word→Bool) :
    let M := (piece tag).ask
    ∃t≤2*x.1+w+2*tag.length+12,let C := M.execute A 0 (M.initial (ReductionLanguages.pair x y)) t
      M.command C=.halt ∧ M.readout C=A (raw (tag++sourceWord x) (List.ofFn y)) := by
  let z := ReductionLanguages.pair x y
  have unique : sourceWord z=pairWord (sourceWord x) (List.ofFn y) := by
    have h := List.cons.inj (RawWriter.pair_word x y)
    simpa only [sourceWord,raw,header,pairWord,List.append_assoc] using h.2
  have input : Fields.word (pairWord (sourceWord x) (List.ofFn y))=z := by
    rw [←unique]
    exact Fields.word_bits z
  obtain ⟨t,le,halt,answer⟩ := run tag (sourceWord x) (List.ofFn y) A
  rw [input] at halt answer
  exact ⟨t,by simpa [bound,sourceWord] using le,halt,answer⟩

end Paper7.CircuitLanguages.Relativized.Counter.Tagged
#print axioms Paper7.CircuitLanguages.Relativized.Counter.Tagged.presented
