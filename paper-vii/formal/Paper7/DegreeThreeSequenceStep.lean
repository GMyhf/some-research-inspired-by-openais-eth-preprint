import Paper7.DegreeThreeSequenceState
import Paper7.NativeValueTotalFile

/-! One actual ordinary step reads the current graph and the first
remaining label pair, performs its literal XOR update and drops that
pair. A real empty-tail test terminates the loop. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Sequence
open NativeDfsControl NativeDfsControl.Files
open scoped Classical
attribute [local irreducible] Computes Prints

theorem requests_empty {l:ℕ} (ps:List (Wired.Pair (Fin l))):
    (requests ps).length=0↔ps=[]:=by
  cases ps <;>simp [requests,NativeDfsLeaf.Product.pair_size]

namespace State
theorem flag:Prints raw (fun p=>[decide (p.pending=[])]):=by
  apply ((copy raw).second.ifEmpty (constant raw [true]) (constant raw [false])).congr
  intro p
  simp only [requests_empty]
  by_cases h:p.pending=[] <;>simp [h]

structure Cons where
  G:PhysicalGraph
  sound:G.Sound
  first:Wired.Pair (Fin G.L)
  rest:List (Wired.Pair (Fin G.L))
def Cons.state (p:Cons):State:=⟨p.G,p.sound,p.first::p.rest⟩
def Cons.job (p:Cons):PhysicalGraph.Job:=p.G.stepJob p.sound p.first

theorem nonempty_step:Computes (raw∘Cons.state)
    (fun p=>decide (p.state.pending=[])::(advance p.state).raw):=by
  let s:=raw∘Cons.state
  have all_:Computes s s:=(copy s).computes
  have job:Computes s (PhysicalGraph.Job.raw∘Cons.job):=all_.first.both all_.second.first
  have update_:=job.then_ (PhysicalGraph.Job.original.reindex Cons.job)
  have tail_:Computes s (fun p=>requests p.rest):=all_.second.second
  have h:Computes s (fun p=>false::(advance p.state).raw):=
    ((constant s [false]).computes.append (update_.both tail_)).congr (fun _=>rfl)
  apply h.congr
  intro p
  simp only [Cons.state,reduceCtorEq,decide_false]

theorem empty_step:Computes (raw∘Subtype.val (p:=fun p:State=>p.pending=[]))
    (fun p=>decide (p.val.pending=[])::(advance p.val).raw):=by
  apply ((copy (raw∘Subtype.val (p:=fun p:State=>p.pending=[]))).tag true).computes.congr
  intro p
  simp [advance,p.property]

theorem original_step:Computes raw (fun p=>decide (p.pending=[])::(advance p).raw):=by
  apply Computes.partition raw (fun p=>decide (p.pending=[])::(advance p).raw)
    (fun p=>decide (p.pending=[])) flag Cons.state (Subtype.val (p:=fun p:State=>p.pending=[])) nonempty_step empty_step
  rintro ⟨G,h,ps⟩
  cases ps with
  | nil=>exact .inr ⟨⟨⟨G,h,[]⟩,rfl⟩,rfl,by simp⟩
  | cons q qs=>exact .inl ⟨⟨G,h,q,qs⟩,rfl,by simp⟩

end State
end Paper7.DegreeThreeHamiltonian.Sequence
#print axioms Paper7.DegreeThreeHamiltonian.Sequence.State.original_step
