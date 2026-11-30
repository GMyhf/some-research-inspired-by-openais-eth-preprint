import Paper7.OrdinaryMenuOneCountFiles
import Paper7.NativeValueWordCompare

/-! On a finite set of real public addresses below the fixed construction
threshold, the suffix machine reads the exact original word. It retains
the same single ordinary counting function and preprocessing program. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.CountingLanguage
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeValueOracle WordClass.Physical
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes

def corrections (bits:Files.Word→Bool) : List Files.Word→(Files.Word→Bool)→Files.Word→Bool
  | [],other,x=>other x
  | w::ws,other,x=>if x=w then bits w else corrections bits ws other x

def corrected {L:Files.Word→Bool} (o:OneCount L) (bits:Files.Word→Bool) (ws:List Files.Word):
    OneCount (corrections bits ws L):=by
  let s:=fun x:Files.Word=>pair x (Fields.natField (o.Z (Fields.word (o.q x))))
  refine ⟨o.Z,o.member,o.q,o.prepare,?_⟩
  change Prints s (fun x=>[corrections bits ws L x])
  induction ws with
  | nil=>exact o.after_
  | cons w ws ih=>
    let addr:=fun x:Files.Word=>(x,w)
    have test:Flag s (fun x=>decide (x=w)):=
      ((copy s).first.both (constant s w)).then_ (WordCompare.equal.reindex addr)
    apply (MaskFile.choose test (constant s [bits w]) ih).congr
    intro x
    by_cases h:x=w <;> simp only [corrections,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false]

theorem corrections_eq (bits other:Files.Word→Bool) (ws:List Files.Word) (x:Files.Word):
    corrections bits ws other x=if x∈ws then bits x else other x:=by
  induction ws with
  | nil=>simp [corrections]
  | cons w ws ih=>
    by_cases h:x=w
    · subst w
      simp [corrections]
    · simp [corrections,h,ih]

#print axioms corrected
#print axioms corrections_eq
end Paper7.OrdinaryMenuPublic.CountingLanguage
