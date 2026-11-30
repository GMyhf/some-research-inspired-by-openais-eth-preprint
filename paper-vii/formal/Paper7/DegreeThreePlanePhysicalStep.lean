import Paper7.DegreeThreePlanePhysicalProgram
import Paper7.NativeValueTotalFile

/-! Fetch the next literal command and its measured edge addresses from
the input tape. The two fixed alternatives run the actual diamond
writer or the original fourteen-slot XOR writer. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Physical
open NativeDfsControl NativeDfsControl.Files
attribute [local irreducible] Computes Prints
structure Single where
  G:PhysicalGraph
  a:Fin G.M
  rest:Script (Split.out ⟨G,a⟩)
structure Double where
  G:PhysicalGraph
  a:Fin G.M
  b:Fin G.M
  ne:a≠b
  rest:Script (xorOut G a b ne)
def Single.state (v:Single):State:=⟨v.G,.single v.a v.rest⟩
def Double.state (v:Double):State:=⟨v.G,.link v.a v.b v.ne v.rest⟩
def liveState:Single⊕Double→State:=Sum.elim Single.state Double.state
def liveKind:Single⊕Double→Bool:=Sum.elim (fun _=>false) (fun _=>true)
def stopped (G:PhysicalGraph):State:=⟨G,.done⟩
def isDone (p:State):Bool:=decide (p.prog.count=0)
def answer (p:State):Word:=isDone p::p.advance.raw

theorem single_step:Computes (State.raw∘Single.state) (answer∘Single.state):=by
  let s:=State.raw∘Single.state
  have h:Computes s s:=(copy s).computes
  let j:=fun p:Single=>(⟨p.G,p.a⟩:Split)
  have job:Computes s (Split.raw∘j):=h.first.both h.second.first.second
  have out:=job.then_ (Split.original.reindex j)
  exact ((constant s [false]).computes.append (out.both h.second.second)).congr (fun _=>rfl)
theorem double_step:Computes (State.raw∘Double.state) (answer∘Double.state):=by
  let s:=State.raw∘Double.state
  have h:Computes s s:=(copy s).computes
  let j:=fun p:Double=>xorJob p.G p.a p.b p.ne
  have host:Computes s (PhysicalGraph.raw∘Double.G):=h.first
  have ids:=host.then_ (slots_file.reindex Double.G)
  have job:Computes s (PhysicalGraph.Job.raw∘j):=ids.both h.second.first.second
  have out:=job.then_ (PhysicalGraph.Job.original.reindex j)
  have final:=out.then_ (slots_file.reindex (PhysicalGraph.Job.update∘j))
  exact ((constant s [false]).computes.append (final.both h.second.second)).congr (fun _=>rfl)
theorem live_step:Computes (State.raw∘liveState) (answer∘liveState):=by
  let s:=State.raw∘liveState
  have leading:Prints s (fun p=>[liveKind p]):=by
    let pkg:=fun p:Single⊕Double=>match p with
      | .inl v=>pair [false] (tally v.a.val)
      | .inr v=>pair [true] (pair (tally v.a.val) (tally v.b.val))
    let rest:=fun p:Single⊕Double=>match p with
      | .inl v=>v.rest.bytes
      | .inr v=>v.rest.bytes
    have enc:Prints s (fun p=>pair (pkg p) (rest p)):=by
      apply (copy s).second.congr
      intro p;cases p <;>rfl
    have h:Prints s pkg:=enc.first
    have marked:pkg=fun p=>pair [liveKind p] (match p with
      | .inl v=>tally v.a.val
      | .inr v=>pair (tally v.a.val) (tally v.b.val)):=by funext p;cases p <;>rfl
    rw [marked] at h;exact h.first
  apply Computes.partition s (answer∘liveState) liveKind leading Sum.inl Sum.inr single_step double_step
  intro e;cases e with
  | inl v=>exact .inl ⟨v,rfl,rfl⟩
  | inr v=>exact .inr ⟨v,rfl,rfl⟩

theorem done_step:Computes (State.raw∘stopped) (answer∘stopped):=
  ((copy (State.raw∘stopped)).tag true).computes
theorem is_done:Prints State.raw (fun p=>[isDone p]):=by
  apply ((copy State.raw).second.ifEmpty (constant State.raw [true]) (constant State.raw [false])).congr
  rintro ⟨g,pr⟩;cases pr <;>simp [isDone,Script.count,Script.bytes,NativeDfsLeaf.Product.pair_size]
theorem original:Computes State.raw answer:=by
  apply Computes.partition State.raw answer isDone is_done liveState stopped live_step done_step
  rintro ⟨g,pr⟩
  cases pr with
  | done=>exact .inr ⟨g,rfl,rfl⟩
  | single a q=>exact .inl ⟨.inl ⟨g,a,q⟩,rfl,rfl⟩
  | link a b ne q=>exact .inl ⟨.inr ⟨g,a,b,ne,q⟩,rfl,rfl⟩
end Paper7.DegreeThreeHamiltonian.PlaneCross.Physical
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Physical.original
