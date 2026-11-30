import Paper7.CircuitLanguageCountTableau
import Paper7.NativeArithmeticClosedPrinter
import Paper7.NativeBooleanInputLists

namespace Paper7.CircuitLanguages.Preparation.CountCompiler
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter UniformTableau
open ReductionLanguages NativeBoolean

def prefixBits (x : Input):=Fields.unary x.1++Fields.bits x
def pairData (x : Input) (y : Fin m→Bool):Input:=
  ⟨(prefixBits x).length+m,Specialize.inputBits (prefixBits x) y⟩
theorem original_pair (x : Input) (y : Fin m→Bool):pairData x y=pair x y:=by
  rw [←Fields.word_bits (pairData x y),←Fields.word_bits (pair x y)]
  apply congrArg Fields.word
  rw [ShortWitness.original_pair]
  change List.ofFn (Specialize.inputBits (prefixBits x) y)=_
  rw [Specialize.inputBits,List.ofFn_fin_append,List.ofFn_get]
  simp only [prefixBits,Relativized.Counter.Tagged.pairWord,Fields.bits,List.length_ofFn,List.append_assoc]

def target (V : Verifier) (x : Input) (m : ℕ):Description:=
  ⟨m,1,Specialize.specialized (prefixBits x) m (ops V ((prefixBits x).length+m))⟩
theorem target_legal (V : Verifier) (x : Input) (m : ℕ):Valid (Evaluation.base m) (target V x m).body:=
  Specialize.specialized_valid _ _ _ (legal V _)
theorem target_value (V : Verifier) (x : Input) (y : Fin m→Bool):
    Evaluation.valueOne m (target V x m).body y=1 ↔ Accepts V.decider (pair x y):=by
  change NativeBoolean.run (Specialize.specialized _ _ _) _ _=1 ↔ _
  rw [Specialize.specialized_value _ _ _ (legal V _) y]
  change Evaluation.valueOne (pairData x y).1 (ops V (pairData x y).1) (pairData x y).2=1 ↔ _
  rw [accepted,original_pair]
def solutionEquiv (V : Verifier) (x : Input) (m : ℕ):
    {y : Fin m→Bool // Evaluation.valueOne m (target V x m).body y=1} ≃
    {y : Fin m→Bool // Accepts V.decider (pair x y)}:=Equiv.subtypeEquivRight (target_value V x)

def parameters (x : Input) (m : ℕ):Fin 4→ℕ:=![m,(prefixBits x).length+m,0,0]
def header:=NativeArithmeticFile.Threshold.Query.header
@[irreducible] def trailer (V : Verifier):Printer Symbol 5:=
  append (Specialize.copyPrinter (.var 4) (.var 0)) (pull (fun _=>1) (writer V))
theorem spelling (V : Verifier) (x : Input) (m : ℕ):
    QueryStream.output header (trailer V) (parameters x m) (prefixBits x)=(target V x m).write:=by
  let p:=prefixBits x
  let v:=parameters x m
  have head_:=NativeArithmeticFile.Threshold.Query.header_printed v p
  have env:QueryStream.dimensions v p ∘ (fun _ : Fin 1=>(1:Fin 5))=Fixed.values (p.length+m):=by funext i;rfl
  have tail_:(trailer V).text (QueryStream.dimensions v p)=NativeBoolean.file (Specialize.copyBlock p.length m)++
      NativeBoolean.file (ops V (p.length+m)):=by
    unfold trailer
    simp only [append,Specialize.copy_printed,pull,Term.eval,env,body_written]
    rfl
  change QueryStream.output header (trailer V) v p=_
  rw [QueryStream.output,show header.text (QueryStream.dimensions v p)=_ from head_,tail_]
  have joined (as bs : List Op):NativeBoolean.file (as++bs)=NativeBoolean.file as++NativeBoolean.file bs:=List.flatMap_append
  simp only [target,Description.write,Specialize.specialized,Specialize.prelude_spelling,joined,Specialize.public_file,
    show v 0=m from rfl,p,List.append_assoc]

end Paper7.CircuitLanguages.Preparation.CountCompiler
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.solutionEquiv
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.spelling


