import Paper7.OrdinaryMenuSemanticMatch
import Paper7.OrdinaryMenuFiniteAnswers

/-! A finite bank of semantic corrections to a public high-bit language.
Tests inspect the original CNF prefix and the four supplied address fields.
The ordinary suffix program retains the original counting function and query. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.ParsedCNF
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeValueOracle WordClass.Physical
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
attribute [local irreducible] Prints Computes

structure Question where
  view:View
  point:Files.Word
  probe:Files.Word
  coordinate:Files.Word
  digit:Files.Word

def Question.raw (q:Question):Files.Word:=
  Explicit.address (input q.view) q.point q.probe q.coordinate q.digit

def Question.fields (q:Question):Files.Word:=pair (pair q.point q.probe) (pair q.coordinate q.digit)
abbrev Key:=Formula×Files.Word
def Question.key (q:Question):Key:=(q.view.p,q.fields)

theorem fields_file:Prints Question.raw Question.fields:=by
  let read:=copy Question.raw
  exact (read.first.first.second.both read.first.second).both read.second

theorem lookup (k:Key):Flag Question.raw (fun q=>decide (q.key=k)):=by
  let src:=Question.raw
  have form:Flag src (fun q=>decide (q.view.p=k.1)):=
    (copy src).first.first.first.then_ ((semantic_flag k.1).reindex Question.view)
  have address:Flag src (fun q=>decide (q.fields=k.2)):=
    (fields_file.both (constant src k.2)).then_ (WordCompare.equal.reindex (fun q:Question=>(q.fields,k.2)))
  apply (ChoiceGrid.and_ form address).congr
  intro q
  apply congrArg (fun b:Bool=>[b])
  apply Bool.eq_iff_iff.mpr
  simp only [Question.key,Prod.ext_iff,Bool.and_eq_true,decide_eq_true_eq]

def override (bits:Key→Bool) : List Key→(Question→Bool)→Question→Bool
  | [],base,q=>base q
  | k::ks,base,q=>if q.key=k then bits k else override bits ks base q

theorem result (bits:Key→Bool) (ks:List Key) (base:Question→Bool) (q:Question):
    override bits ks base q=if q.key∈ks then bits q.key else base q:=by
  induction ks with
  | nil=>simp [override]
  | cons k ks ih=>
    by_cases equal:q.key=k
    · subst k
      simp [override]
    · simp [override,equal,ih]

theorem corrected {L:Files.Word→Bool} (o:CountingLanguage.OneCount L) (bits:Key→Bool) (ks:List Key):
    ∃T:Files.Word→Bool,∃u:CountingLanguage.OneCount T,
      u.Z=o.Z ∧ u.q=o.q ∧ ∀q:Question,T q.raw=override bits ks (L∘Question.raw) q:=by
  let src:=fun w:Files.Word=>pair w (Fields.natField (o.Z (Fields.word (o.q w))))
  have suffix:Flag (src∘Question.raw) (override bits ks (L∘Question.raw)):=by
    induction ks with
    | nil=>exact o.after_.reindex Question.raw
    | cons k ks ih=>
      have test:Flag (src∘Question.raw) (fun q=>decide (q.key=k)):=
        (copy (src∘Question.raw)).first.then_ (lookup k)
      apply (MaskFile.choose test (constant _ [bits k]) ih).congr
      intro q
      by_cases equal:q.key=k <;>
        simp only [override,equal,decide_true,decide_false,Bool.false_eq_true,if_true,if_false]
  obtain ⟨f,post,law⟩:=CountingLanguage.extend suffix
  let T:=fun w:Files.Word=>(f (src w))[0]?.getD false
  have flag:Flag src T:=at_bit (post.reindex src) (constant src [])
  refine ⟨T,⟨o.Z,o.member,o.q,o.prepare,flag⟩,rfl,rfl,?_⟩
  intro q
  have correct:=law q
  change f (src q.raw)=[override bits ks (L∘Question.raw) q] at correct
  change (f (src q.raw))[0]?.getD false=_
  rw [correct]
  rfl

#print axioms lookup
#print axioms result
#print axioms corrected
end Paper7.OrdinaryMenuPublic.LiteralFiles.ParsedCNF
