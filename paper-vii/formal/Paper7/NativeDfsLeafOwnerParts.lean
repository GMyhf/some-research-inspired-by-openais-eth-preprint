import Paper7.NativeDfsLeafOwnerFile
import Paper7.NativeDfsFileSplit
/-! Recover the two original creation fields as separate physical
words, using the root counts actually present in the same leaf source.
The following port window has precisely its original variable length. -/
noncomputable section
namespace Paper7.NativeDfsLeaf.OwnerFile
open NativeDfsControl NativeDfsControl.Files NativeDfsNetwork.Directory
open CircuitEncoding.Code
def Query.w (q:Query):ℕ:=Creation.originWidth q.g.RV q.g.RE
def Query.depthBits (q:Query):List Bool:=field q.w (q.g.origin q.i.val).1
def Query.idBits (q:Query):List Bool:=field q.w (q.g.origin q.i.val).2
def Query.ports (q:Query):List Bool:=q.spin (Bool.not q.left)
def Query.fields (q:Query):List Bool:=pair q.g.archive (pair q.depthBits (pair q.idBits q.ports))

theorem width_:Prints Query.source (fun i=>tally i.w):=by
  have params:=(copy Query.source).first.first.first
  have v:=params.second.second.second.first.tallyTimes 7
  have e:=params.second.second.second.second.tallyTimes 24
  exact (v.tallyAdd e).successor

theorem separated:Prints Query.source Query.fields:=by
  have data:Prints Query.source (fun i=>i.depthBits++(i.idBits++i.ports)):=by
    apply request.second.congr;intro i;exact List.append_assoc ..
  have a:Prints Query.source (fun i=>pair i.depthBits (i.idBits++i.ports)):=
    (width_.both data).then_ (splitAt_ _ _ _ (fun i=>by simp only [tally,Query.depthBits,List.length_replicate,field_length]))
  have b:Prints Query.source (fun i=>pair i.idBits i.ports):=
    (width_.both a.second).then_ (splitAt_ _ _ _ (fun i=>by simp only [tally,Query.idBits,List.length_replicate,field_length]))
  exact request.first.both (a.first.both b)
end Paper7.NativeDfsLeaf.OwnerFile
#print axioms Paper7.NativeDfsLeaf.OwnerFile.separated
