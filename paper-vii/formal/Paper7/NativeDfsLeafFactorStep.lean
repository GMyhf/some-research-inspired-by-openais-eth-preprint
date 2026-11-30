import Paper7.NativeDfsFileOperations
import Paper7.NativeDfsLeafRingFiles
import Paper7.NativeDfsFileCallback
/-! One real iteration of the product over vertices. The request
contains only the original frame/mask and the actual vertex ordinal.
The external answer is read back once and multiplied into the full
word. The last remaining unary marker controls the transition. -/
noncomputable section
namespace Paper7.NativeDfsLeaf.Product
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.RingFiles
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def state (context_:List Bool) (s w ell i rem:ℕ) (acc:Element s w ell):List Bool:=
  pair (pair context_ (head s w ell)) (pair (tally i) (pair (tally rem) (block s w ell acc)))

structure Factor where
  s:ℕ
  w:ℕ
  ell:ℕ
  index:ℕ
  remaining:ℕ
  context_:List Bool
  acc:Element s w ell
  entry:Element s w ell

namespace Factor
def start (a:Factor):List Bool:=false::state a.context_ a.s a.w a.ell a.index (a.remaining+1) a.acc
def req (a:Factor):List Bool:=pair a.context_ (tally a.index)
def response (a:Factor):List Bool:=block a.s a.w a.ell a.entry
def updated (a:Factor):=a.acc*a.entry
def result (a:Factor):List Bool:=if a.remaining=0 then true::block a.s a.w a.ell a.updated else
  false::state a.context_ a.s a.w a.ell (a.index+1) a.remaining a.updated

theorem readState:Prints start (fun a=>state a.context_ a.s a.w a.ell a.index (a.remaining+1) a.acc):=
  dropOne (fun _:Factor=>false) _

theorem issue:Prints start req:=by
  have v:=readState
  exact v.first.first.both v.second.first

def resumed (a:Factor):List Bool:=pair a.response a.start

theorem resume_:Prints resumed result:=by
  let here:Prints resumed (fun a=>state a.context_ a.s a.w a.ell a.index (a.remaining+1) a.acc):=(snd_ response start).then_ readState
  have ans:Prints resumed response:=fst_ response start
  have next_:=here.second.first.successor
  have rest_:=here.second.second.first.then_ (predecessor (fun a:Factor=>a.remaining))
  have prod:Prints resumed (fun a=>block a.s a.w a.ell a.updated):=
    RingFiles.computed true Factor.s Factor.w Factor.ell Factor.acc Factor.entry here.first.second here.second.second.second ans
  have go:=here.first.both (next_.both (rest_.both prod))
  apply (rest_.ifEmpty (prod.tag true) (go.tag false)).congr;intro a
  simp only [tally,List.length_replicate,result,updated,state]

theorem ordinary (D:Decider) (d:Fin D.k):
    ∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀(a:Factor) (t W:ℕ),
      FileCall.Returns D d (Fields.word a.req) (Fields.word a.response) t W →
      let P:=C*(a.start.length+a.response.length+1)^e
      ∃u≤P+t,FileCall.Returns Z o (Fields.word a.start) (Fields.word a.result) u (P+W):=
  callback issue resume_ D d
end Factor
end Paper7.NativeDfsLeaf.Product
#print axioms Paper7.NativeDfsLeaf.Product.Factor.ordinary
