import Paper7.NativeDfsExtensionLeafOps
import Paper7.NativeDfsExtensionLeafProduct
import Paper7.NativeDfsLeafMaskFile
/-! One physical summation round issues the product subroutine on
this mask, accumulates all coordinates and tests true binary overflow.
No number exponential in the mask width is supplied to a tape. -/
noncomputable section
namespace Paper7.NativeDfsExtension.Leaf.MaskSum
open NativeDfsControl NativeDfsControl.Files
open NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def fixed (ctx:List Bool) (s:Use) (N:ℕ):List Bool:=
  pair ctx (pair (tally N) (pair (head s) (block s 1)))
def state (ctx:List Bool) (s:Use) (N:ℕ) (bits:List Bool) (acc:Cell s):List Bool:=
  pair (fixed ctx s N) (pair bits (block s acc))

structure Sample where
  s:Use
  N:ℕ
  cursor:NativeDfsLeaf.MaskFile.Cursor
  ctx:List Bool
  acc:Cell s
  product:Cell s

namespace Sample
def start (a:Sample):List Bool:=false::state a.ctx a.s a.N (NativeDfsLeaf.MaskFile.mask a.cursor.E a.cursor.n) a.acc
def request (a:Sample):List Bool:=Product.state (pair a.ctx (NativeDfsLeaf.MaskFile.mask a.cursor.E a.cursor.n)) a.s 0 a.N 1
def response (a:Sample):List Bool:=block a.s a.product
def result (a:Sample):List Bool:=if a.cursor.n+1=2^a.cursor.E then true::block a.s (a.acc+a.product) else
  false::state a.ctx a.s a.N (NativeDfsLeaf.MaskFile.mask a.cursor.E (a.cursor.n+1)) (a.acc+a.product)

theorem readState:Prints start (fun a=>state a.ctx a.s a.N (NativeDfsLeaf.MaskFile.mask a.cursor.E a.cursor.n) a.acc):=
  dropOne (fun _:Sample=>false) _
theorem issue:Prints start request:=by
  have f:=readState.first;have bit_:=readState.second.first
  have local_:=f.first.both bit_
  exact (local_.both f.second.second.first).both ((constant start []).both (f.second.first.both f.second.second.second))

def resumed (a:Sample):List Bool:=pair a.response a.start
theorem resume_:Prints resumed result:=by
  have p:=(snd_ response start).then_ readState
  have ret:=fst_ response start
  have q:Prints resumed (fun a=>block a.s (a.acc+a.product)):=
    operation false Sample.s Sample.acc Sample.product p.first.second.second.first p.second.second ret
  have next_:=p.second.first.then_ (NativeDfsLeaf.MaskFile.advanced.reindex Sample.cursor)
  have flag:=next_.then_ (NativeDfsLeaf.MaskFile.takeBit _ _);have bits:=next_.then_ (dropOne _ _)
  have cont:=p.first.both (bits.both q)
  apply (NativeDfsLeaf.MaskFile.choose flag (q.tag true) (cont.tag false)).congr;intro a
  by_cases last:a.cursor.n+1=2^a.cursor.E <;>simp [last,result,state]

theorem ordinary (D:Decider) (d:Fin D.k):∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀(a:Sample) (t W:ℕ),
    FileCall.Returns D d (Fields.word a.request) (Fields.word a.response) t W →
    let P:=C*(a.start.length+a.response.length+1)^e
    ∃u≤P+t,FileCall.Returns Z o (Fields.word a.start) (Fields.word a.result) u (P+W):=
  callback issue resume_ D d
end Sample
end Paper7.NativeDfsExtension.Leaf.MaskSum
#print axioms Paper7.NativeDfsExtension.Leaf.MaskSum.Sample.ordinary
