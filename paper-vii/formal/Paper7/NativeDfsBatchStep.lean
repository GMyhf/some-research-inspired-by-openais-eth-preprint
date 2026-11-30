import Paper7.NativeDfsFileOperations
import Paper7.NativeDfsFileCallback

/-! A real counted query appends its entire returned word. The next
request reads the saved context and the actual unary ordinal. -/
noncomputable section
namespace Paper7.NativeDfsBatch
open NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def state (context_:Word) (i rem:ℕ) (acc:Word):Word:=
  pair context_ (pair (tally i) (pair (tally rem) acc))

structure Step where
  context_:Word
  index:ℕ
  remaining:ℕ
  acc:Word
  answer:Word

namespace Step
def start (a:Step):Word:=false::state a.context_ a.index (a.remaining+1) a.acc
def request (a:Step):Word:=pair a.context_ (tally a.index)
def result (a:Step):Word:=if a.remaining=0 then true::(a.acc++a.answer) else
  false::state a.context_ (a.index+1) a.remaining (a.acc++a.answer)
def resumed (a:Step):Word:=pair a.answer a.start

theorem saved:Prints start (fun a=>state a.context_ a.index (a.remaining+1) a.acc):=
  dropOne (fun _:Step=>false) _
theorem issue:Prints start request:=saved.first.both saved.second.first

theorem resume_:Prints resumed result:=by
  have here:Prints resumed (fun a=>state a.context_ a.index (a.remaining+1) a.acc):=
    (snd_ Step.answer start).then_ saved
  have answer:Prints resumed Step.answer:=fst_ Step.answer start
  have next_:=here.second.first.successor
  have rest_:=here.second.second.first.then_ (predecessor Step.remaining)
  have out:=here.second.second.second.append answer
  have go:=here.first.both (next_.both (rest_.both out))
  apply (rest_.ifEmpty (out.tag true) (go.tag false)).congr
  intro a
  simp only [tally,List.length_replicate,result,state]

theorem ordinary (D:Decider) (d:Fin D.k):
    ∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀(a:Step) (t W:ℕ),
      FileCall.Returns D d (Fields.word a.request) (Fields.word a.answer) t W →
      let P:=C*(a.start.length+a.answer.length+1)^e
      ∃u≤P+t,FileCall.Returns Z o (Fields.word a.start) (Fields.word a.result) u (P+W):=
  callback issue resume_ D d

end Step
end Paper7.NativeDfsBatch
#print axioms Paper7.NativeDfsBatch.Step.ordinary
