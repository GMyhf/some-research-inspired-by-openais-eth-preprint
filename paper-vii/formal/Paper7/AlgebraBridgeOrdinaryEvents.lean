import Paper7.AlgebraBridgeOrdinaryReplies
import Paper7.NativeDfsStackOrdinary
import Paper7.NativeDfsStackSpace

/-! Translate the real graph instruction into the existing physical
stack protocol. A fork saves exactly the right child and descends into
the left; a finished instruction returns its tagged binary reply. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile

def fresh (p:Endpoint):Word:=false::p.raw
def actionEvent (N:ℕ):Action→Event
  | .finish v=>.complete (reply (width N) v)
  | .fork l r=>.descend (fresh l) (fresh r)

def Action.forked:Action→Bool
  | .finish _=>false
  | .fork _ _=>true

def Action.payload (N:ℕ):Action→Word
  | .finish v=>reply (width N) v
  | .fork l r=>pair l.raw r.raw

theorem action_word (N:ℕ) (a:Action):a.word N=a.forked::a.payload N:=by cases a <;>rfl

theorem action_event:Prints (fun p:ℕ×Action=>p.2.word p.1)
    (fun p=>(actionEvent p.1 p.2).code):=by
  let src:=fun p:ℕ×Action=>p.2.word p.1
  let out:=fun p:ℕ×Action=>(actionEvent p.1 p.2).code
  have flag:Prints src (fun p=>[p.2.forked]):=
    ((copy src).congr (fun p=>action_word p.1 p.2)).then_
      (NativeDfsLeaf.MaskFile.takeBit (fun p:ℕ×Action=>p.2.forked) (fun p=>p.2.payload p.1))
  let L:=fun p:ℕ×Option ℕ=>(p.1,Action.finish p.2)
  let R:=fun p:ℕ×Endpoint×Endpoint=>(p.1,Action.fork p.2.1 p.2.2)
  apply partition src out (fun p=>p.2.forked) flag L R
  · exact (dropOne (fun _:ℕ×Option ℕ=>false) (fun p=>reply (width p.1) p.2)).tag true
  · have parts:Prints (src∘R) (fun p=>pair p.2.1.raw p.2.2.raw):=
      dropOne (fun _:ℕ×Endpoint×Endpoint=>true) (fun p=>pair p.2.1.raw p.2.2.raw)
    exact ((parts.first.tag false).both (parts.second.tag false)).tag true |>.tag false
  · rintro ⟨N,a⟩
    cases a with
    | finish v=>exact .inl ⟨⟨N,v⟩,rfl,rfl⟩
    | fork l r=>exact .inr ⟨⟨N,l,r⟩,rfl,rfl⟩

theorem entry_event:Computes fresh (fun p=>(actionEvent p.total p.inspect).code):=
  (dropOne (fun _:Endpoint=>false) Endpoint.raw).computes.then_
    (Endpoint.original_node.then_ (action_event.reindex (fun p:Endpoint=>(p.total,p.inspect))).computes)

end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.entry_event
