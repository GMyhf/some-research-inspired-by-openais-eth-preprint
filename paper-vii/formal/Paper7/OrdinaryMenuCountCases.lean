import Paper7.OrdinaryMenuCountingLanguage
import Paper7.GlobalLayoutNativeDecode

/-! The ordinary program may choose an active or inactive subroutine at
run time. Both subroutines are total polynomial-time machines, with a
specified meaning on their respective parts of the parsed input. A solver
for a bit language can range over an entire physically printed batch. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.CountCases
open NormalBarrier.QuotientRecovery
open NativeDfsControl NativeDfsControl.Files NativeValueOracle NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
attribute [local irreducible] Prints Computes

theorem cases_ {X : Type} (s : X → Files.Word) (p : X → Prop) [DecidablePred p]
    (on_ : {x // p x} → Files.Word) (off : {x // ¬p x} → Files.Word)
    (flag : Prints s (fun x => [decide (p x)]))
    (yes : Prints (s ∘ Subtype.val) on_) (no : Prints (s ∘ Subtype.val) off) :
    Prints s (fun x => if h : p x then on_ ⟨x,h⟩ else off ⟨x,h⟩) := by
  obtain ⟨u,runU,worksU⟩ := CountingLanguage.extend yes
  obtain ⟨v,runV,worksV⟩ := CountingLanguage.extend no
  apply (MaskFile.choose flag (runU.reindex s) (runV.reindex s)).congr
  intro x
  by_cases h : p x
  · simpa only [decide_eq_true h, if_true, dif_pos h] using worksU ⟨x,h⟩
  · simpa only [decide_eq_false h, Bool.false_eq_true, if_false, dif_neg h] using worksV ⟨x,h⟩

def TableReduction (L : Files.Word → Bool) (F : Input → ℕ) : Prop :=
  ∃Q : Input → List Files.Word, Prints Fields.bits (fun x => FoldFiles.frames (Q x)) ∧
    Prints (fun x => pair (Fields.bits x) ((Q x).map L)) (fun x => Fields.natField (F x))

theorem solve {L : Files.Word → Bool} {F : Input → ℕ} (h : TableReduction L F)
    (decides : Prints id (fun q => [L q])) : CountFP F := by
  obtain ⟨Q,prepared,finish⟩ := h
  have listed : Prints Fields.bits (fun x => FoldFiles.frames ((Q x).map id)) := by
    simpa only [List.map_id] using prepared
  have answers : Prints Fields.bits (fun x => (Q x).map L) := by
    apply (GlobalLayout.NativeDecode.concat Fields.bits Q id (fun q => [L q]) listed decides).congr
    intro x
    induction Q x with
    | nil => rfl
    | cons a qs ih => simp only [List.flatMap_cons, List.singleton_append, List.map_cons, ih]
  exact ((copy Fields.bits).both answers).then_ finish

theorem decide {L : Files.Word → Bool} (h : CountingLanguage.OneCount L) (collapse : CountsInFP) :
    Prints id (fun x => [L x]) := by
  have count := (collapse h.Z h.member).reindex (fun q => Fields.word (h.q q))
  have data := (h.prepare.congr (fun q => (Fields.bits_word (h.q q)).symm)).then_ count
  exact ((copy id).both data).then_ h.after_

theorem equivalence {L : Files.Word → Bool} (one : CountingLanguage.OneCount L)
    (hard : ∀F : Input → ℕ, SharpP F → TableReduction L F) :
    Prints id (fun x => [L x]) ↔ CountsInFP :=
  ⟨fun solver F sharp => solve (hard F sharp) solver, decide one⟩

end Paper7.OrdinaryMenuPublic.CountCases
#print axioms Paper7.OrdinaryMenuPublic.CountCases.cases_
#print axioms Paper7.OrdinaryMenuPublic.CountCases.equivalence
