import Paper7.NativeDfsFrameAccess
import Paper7.NativeDfsRootEmbedFile
import Paper7.NativeDfsFileCallback
/-! The retained creation metadata determines both the actual
subroutine request and the later root-extension/frozen-width
conversion. Dynamic bit width is carried by the current leaf. -/
noncomputable section
namespace Paper7.NativeDfsLeaf.LocalCall
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.RingFiles
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure Metadata where
  p:ℕ
  w:ℕ
  ell:ℕ
  e:ℕ
  desc:List Bool
  id:List Bool
  ports:List Bool

def Metadata.work (a:Metadata):List Bool:=pair (tally a.w) (pair (tally a.ell) (tally a.e))
def Metadata.record (a:Metadata):List Bool:=pair (tally a.p) a.desc
def Metadata.fields (a:Metadata):List Bool:=pair a.work (pair a.id a.ports)
def Metadata.file (a:Metadata) (tag:Bool):List Bool:=tag::pair a.record a.fields
def Metadata.request (a:Metadata):List Bool:=pair a.desc (pair a.id a.ports)

theorem prepared (tag:Bool):Prints (fun a:Metadata=>a.file tag) Metadata.request:=by
  have fields_:=dropOne (fun _:Metadata=>tag) (fun a:Metadata=>pair a.record a.fields)
  exact fields_.first.second.both fields_.second.second

theorem convertInput {α:Type u} (tag:Bool) (metadata:α→Metadata) (answer:α→List Bool):
    Prints (fun i=>pair (answer i) ((metadata i).file tag)) (fun i=>Fields.bits (RawFamily.binarySource (by decide:4≤252)
      (RootWord.dims (metadata i).p (metadata i).w (metadata i).ell (metadata i).e) (answer i))):=by
  let src:=fun i=>pair (answer i) ((metadata i).file tag)
  have s_:=copy src;have a:=s_.second.then_ (dropOne (fun _:α=>tag) (fun i=>pair (metadata i).record (metadata i).fields))
  apply Files.frame _ _ _ _ _ s_.first;intro j;fin_cases j
  · exact a.first.first
  · exact a.second.first.first
  · exact a.second.first.second.first
  · exact a.second.first.second.second
end Paper7.NativeDfsLeaf.LocalCall
#print axioms Paper7.NativeDfsLeaf.LocalCall.convertInput
