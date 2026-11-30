import SharpSparseEvents
import PhysicalGreedyBudget

namespace ETHSharpOuter.SparseDfs
open Paper7 Paper7.NativeDfsControl
open Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Routines
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (mask size)

abbrev Event := BranchEvent ⊕ LeafEvent

def Event.tag : Event → Bool := Sum.elim (fun _=>false) (fun _=>true)
def Event.payload : Event → Word := Sum.elim BranchEvent.input LeafEvent.input
def Event.wire (e : Event) : Word := e.tag::e.payload
def Event.result : Event → Word := Sum.elim BranchEvent.output LeafEvent.output

/-- The leaf kernel is not entered on a branch. The branch packet already
contains the actual two child records from the certified search callback. -/
theorem dispatch (D : Decider) (d : Fin D.k) :
    ∃ Z : Routine, ∃ A a C c B b : ℕ, ∀ (e : Event) (t W : ℕ),
    (∀ l, e=.inr l →
      FileCall.Returns D d (Fields.word l.request) (Fields.word (mask l.add.width l.add.leaf)) t W) →
    let price := A*(e.payload.length+1)^a
    let extra := match e with
      | .inl p => B*(p.input.length+1)^b
      | .inr l => C*(l.input.length+(mask l.add.width l.add.leaf).length+1)^c
    ∃ u≤price+extra+(if e.tag then t else 0),
      Z.takes e.wire e.result u (price+extra+(if e.tag then W else 0)) := by
  obtain ⟨L,l,B,b,branch⟩ := branch_run.returns
  obtain ⟨R,r,C,c,leaf⟩ := leaf_run D d
  obtain ⟨Z,A,a,chosen⟩ := marked ⟨L,l⟩ ⟨R,r⟩
  refine ⟨Z,A,a,C,c,B,b,?_⟩
  intro e t W legal
  cases e with
  | inl e =>
    obtain ⟨x,hx,done_⟩ := branch e
    obtain ⟨y,hy,done_⟩ := chosen false e.input e.output x x done_
    exact ⟨y,by change y≤A*(e.input.length+1)^a+B*(e.input.length+1)^b+0;omega,
      space_mono done_ (by change A*(e.input.length+1)^a+x≤A*(e.input.length+1)^a+B*(e.input.length+1)^b+0;omega)⟩
  | inr e =>
    obtain ⟨x,hx,done_⟩ := leaf e t W (legal e rfl)
    obtain ⟨y,hy,done_⟩ := chosen true e.input e.output x
      (C*(e.input.length+(mask e.add.width e.add.leaf).length+1)^c+W) done_
    exact ⟨y,by change y≤A*(e.input.length+1)^a+C*(e.input.length+(mask e.add.width e.add.leaf).length+1)^c+t;omega,
      by simpa only [Nat.add_assoc] using done_⟩

/-- A fixed ordinary search is executed first, then its occupied branch/leaf
tag physically dispatches one of two fixed continuations. -/
theorem search_then_event (H : Decider) (h₀ : Fin H.k) (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a C c B b : ℕ,
    ∀ (src : Word) (e : Event) (v U t W : ℕ),
    FileCall.Returns H h₀ (Fields.word src) (Fields.word e.wire) v U →
    (∀ l,e=.inr l → FileCall.Returns D d (Fields.word l.request) (Fields.word (mask l.add.width l.add.leaf)) t W) →
    let p := A*(e.payload.length+1)^a
    let q := match e with
      | .inl g => B*(g.input.length+1)^b
      | .inr l => C*(l.input.length+(mask l.add.width l.add.leaf).length+1)^c
    ∃ u≤v+1+p+q+(if e.tag then t else 0),
      FileCall.Returns Z o (Fields.word src) (Fields.word e.result) u
        (max U (p+q+(if e.tag then W else 0))) := by
  obtain ⟨Z,A,a,C,c,B,b,stage⟩ := dispatch D d
  refine ⟨call H h₀ Z.device,slot h₀ Z.out,A,a,C,c,B,b,?_⟩
  intro src e v U t W ret leaf
  obtain ⟨x,hx,done_⟩ := stage e t W leaf
  obtain ⟨u,hu,all_⟩ := FileCall.executed H h₀ Z.device Z.out _ _ _ v x U _ ret done_
  exact ⟨u,by omega,all_⟩

#print axioms dispatch
#print axioms search_then_event
end ETHSharpOuter.SparseDfs

