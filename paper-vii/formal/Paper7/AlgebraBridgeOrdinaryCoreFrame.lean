import Paper7.AlgebraBridgeOrdinaryCoreNode

/-! One fixed ordinary routine performs every core-plan stack operation:
enter a graph, resume after its left child, and combine the two plans
after its right child. Every graph in a request is physically printed. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary.CorePlan
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile
open PermissionBridgeQuery (Plan)

abbrev Next:=Endpoint×Plan

def nextRaw (p:Next):Word:=resume (fresh p.1) (word p.1.total p.2)
def parentProduct (N:ℕ) (v:Plan):Word:=true::pair (tally N) (word N v)
def nextEvent (p:Next):Event:=.descend (fresh p.1) (parentProduct p.1.total p.2)
def joinRaw (p:MergeJob):Word:=resume (parentProduct p.total p.left) (word p.total p.right)
def joinEvent (p:MergeJob):Event:=.complete (word p.total (PermissionBridgeQuery.merge p.left p.right))

theorem next_file:Prints nextRaw (fun p=>(nextEvent p).code):=by
  have src:Prints nextRaw (fun p=>pair (fresh p.1) (word p.1.total p.2)):=
    dropOne (fun _:Next=>true) (fun p=>pair (fresh p.1) (word p.1.total p.2))
  have child:=src.first
  have body:=child.then_ (dropOne (fun _:Next=>false) (fun p=>p.1.raw))
  have parent:Prints nextRaw (fun p=>parentProduct p.1.total p.2):=(body.first.both src.second).tag true
  exact (child.both parent).tag true |>.tag false

theorem join_file:Computes joinRaw (fun p=>(joinEvent p).code):=by
  have src:Prints joinRaw (fun p=>pair (parentProduct p.total p.left) (word p.total p.right)):=
    dropOne (fun _:MergeJob=>true) (fun p=>pair (parentProduct p.total p.left) (word p.total p.right))
  have parent:=src.first.then_ (dropOne (fun _:MergeJob=>true)
    (fun p=>pair (tally p.total) (word p.total p.left)))
  have query:Prints joinRaw MergeJob.raw:=parent.first.both (parent.second.both src.second)
  exact query.computes.then_ merge_file |>.then_
    ((copy (fun p:MergeJob=>word p.total (PermissionBridgeQuery.merge p.left p.right))).tag true).computes

abbrev Returned:=Next⊕MergeJob
def Returned.raw:Returned→Word
  | .inl p=>nextRaw p
  | .inr p=>joinRaw p
def Returned.event:Returned→Event
  | .inl p=>nextEvent p
  | .inr p=>joinEvent p
def Returned.parent:Returned→Word
  | .inl p=>fresh p.1
  | .inr p=>parentProduct p.total p.left
def Returned.value:Returned→Word
  | .inl p=>word p.1.total p.2
  | .inr p=>word p.total p.right
def Returned.joined:Returned→Bool
  | .inl _=>false
  | .inr _=>true
def Returned.body:Returned→Word
  | .inl p=>p.1.raw
  | .inr p=>pair (tally p.total) (word p.total p.left)

theorem returned_file:Computes Returned.raw (fun p=>p.event.code):=by
  have src:Prints Returned.raw (fun p=>resume p.parent p.value):=
    (copy Returned.raw).congr (fun p=>by cases p <;>rfl)
  have body:=src.then_ (dropOne (fun _:Returned=>true) (fun p=>pair p.parent p.value))
  have parent:Prints Returned.raw (fun p=>p.joined::p.body):=
    body.first.congr (fun p=>by cases p <;>rfl)
  have flag:=parent.then_ (NativeDfsLeaf.MaskFile.takeBit Returned.joined Returned.body)
  apply Computes.partition Returned.raw (fun p=>p.event.code) Returned.joined flag
    Sum.inl Sum.inr next_file.computes join_file
  intro p;cases p with
  | inl p=>exact .inl ⟨p,rfl,rfl⟩
  | inr p=>exact .inr ⟨p,rfl,rfl⟩

abbrev Frame:=Endpoint⊕Returned
def Frame.raw:Frame→Word
  | .inl p=>fresh p
  | .inr p=>p.raw
def Frame.event:Frame→Event
  | .inl p=>stepEvent p p.inspect
  | .inr p=>p.event
def Frame.resumed:Frame→Bool
  | .inl _=>false
  | .inr _=>true
def Frame.body:Frame→Word
  | .inl p=>p.raw
  | .inr p=>pair p.parent p.value

theorem frame_file:Computes Frame.raw (fun p=>p.event.code):=by
  have src:Prints Frame.raw (fun p=>p.resumed::p.body):=
    (copy Frame.raw).congr (fun p=>by rcases p with p|p; rfl; cases p <;>rfl)
  have flag:=src.then_ (NativeDfsLeaf.MaskFile.takeBit Frame.resumed Frame.body)
  apply Computes.partition Frame.raw (fun p=>p.event.code) Frame.resumed flag
    Sum.inl Sum.inr entry_file returned_file
  intro p;cases p with
  | inl p=>exact .inl ⟨p,rfl,rfl⟩
  | inr p=>exact .inr ⟨p,rfl,rfl⟩

def Takes (s:Word) (e:Event):Prop:=∃p:Frame,p.raw=s ∧ p.event=e

theorem entered (p:Endpoint):Takes (fresh p) (stepEvent p p.inspect):=⟨.inl p,rfl,rfl⟩
theorem left_returned (p:Next):Takes (nextRaw p) (nextEvent p):=⟨.inr (.inl p),rfl,rfl⟩
theorem right_returned (p:MergeJob):Takes (joinRaw p) (joinEvent p):=⟨.inr (.inr p),rfl,rfl⟩

end Paper7.PermissionBridgeOrdinary.CorePlan
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.frame_file
