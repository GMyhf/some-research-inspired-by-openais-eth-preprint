import SharpSparseEventLink

namespace ETHSharpOuter.SparseDfs
open Paper7 Paper7.NativeDfsControl
open Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.NativeDfsLeaf.MaskFile (mask size)
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.MainSparse (Form widthAtMost sparsify weight depthConstant)
open scoped BigOperators

private theorem live_step {V : Type} {f : Form V→ℕ} {x y} (p : LogicalStep f x y) : halts x=false := by
  cases p <;> rfl

set_option maxHeartbeats 900000 in
/-- Same-run sharp sparse traversal, conditional on actual certified search
and leaf FileCalls. The abstract tree is used only for the proof; no tree
enumeration or materialized leaf list is a physical input. -/
theorem linked_sharp_walk (H : Decider) (h₀ : Fin H.k) (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a C c B b K k : ℕ,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (F : Form V) (clauseWidth : ℕ)
      (weight_ : (V→Bool)→ℕ) (w n : ℕ) (static : Word) (node : SparseTree V→Word)
      (req : Form V→Word) (s : ℕ→List (SparseTree V)×ℕ) (ev : ℕ→Event)
      (searchT searchW leafT leafW : ℕ→ℕ),
    2≤clauseWidth → widthAtMost F clauseWidth →
    s 0=([sparsify F clauseWidth (ETHSharpOuter.sourceParameter clauseWidth (Fintype.card V))],0) →
    (s n).1=[] →
    (∀ j<n, Linked static node req (fun G=>weight G weight_) w (s j) (s (j+1)) (ev j)) →
    (∀ j<n, FileCall.Returns H h₀ (Fields.word (false::logicalFile static node w (s j)))
      (Fields.word (ev j).wire) (searchT j) (searchW j)) →
    (∀ j<n,∀ l, ev j=.inr l→
      FileCall.Returns D d (Fields.word l.request) (Fields.word (mask l.add.width l.add.leaf)) (leafT j) (leafW j)) →
    let states := fun j => logicalFile static node w (s j)
    let price := fun j => A*((ev j).payload.length+1)^a
    let extra := fun j => match ev j with
      | .inl g => B*(g.input.length+1)^b
      | .inr l => C*(l.input.length+(mask l.add.width l.add.leaf).length+1)^c
    let visits := fun j => searchT j+1+price j+extra j+(if (ev j).tag then leafT j else 0)
    let rooms := fun j => max (searchW j) (price j+extra j+(if (ev j).tag then leafW j else 0))
    let fixed := K*((states 0).length+(states n).length+1)^k
    (∃ u≤fixed+spent states visits n,
      FileCall.Returns Z o (Fields.word (states 0))
        (Fields.word (stateFile static [] (mask w (weight F weight_)))) u
        (max fixed (spaceAt states rooms n))) ∧
    let v := Fintype.card V
    let M := ETHSharpOuter.sourceParameter clauseWidth v
    n≤4*(depthConstant clauseWidth M*v+1)*2^(v/ETHSharpOuter.quota (ETHSharpOuter.sourceScale v)) := by
  obtain ⟨Z,o,A,a,C,c,B,b,K,k,run_⟩ := physical_walk H h₀ D d
  refine ⟨Z,o,A,a,C,c,B,b,K,k,?_⟩
  intro V fintype de F clauseWidth weight_ w n static node req s ev searchT searchW leafT leafW k2 wf
    init done_ linked search leaf
  have p (j : ℕ) (hj : j<n) := linked_semantics (linked j hj)
  obtain ⟨_,count,visitbound⟩ := finished_sharp F clauseWidth k2 wf weight_ s n init done_
    (fun j hj=>(p j hj).1)
  have start : halts (s 0)=false := by rw [init];rfl
  have end_ : halts (s n)=true := by unfold halts;rw [done_];rfl
  have not_done (j : ℕ) (hj : j<n) : halts (s j)=false := live_step (p j hj).1
  have ret := run_ n (fun j=>logicalFile static node w (s j)) ev searchT searchW leafT leafW
    (fun j=>halts (s j)) start end_ (fun j hj=>⟨not_done j hj,(p j hj).2,search j hj,leaf j hj⟩)
  obtain ⟨u,hu,out⟩ := ret
  refine ⟨⟨u,hu,?_⟩,visitbound⟩
  have output_ : logicalFile static node w (s n)=stateFile static [] (mask w (weight F weight_)) := by
    unfold logicalFile
    rw [done_,count]
    rfl
  change FileCall.Returns Z o _ (Fields.word (logicalFile static node w (s n))) u _ at out
  exact congrArg Fields.word output_ ▸ out

theorem count_fits {V : Type} [Fintype V] [DecidableEq V] (F : Form V) :
    weight F (fun _ => (1 : ℕ)) < 2^(Fintype.card V+1) := by
  classical
  have h : weight F (fun _ => (1 : ℕ)) ≤ ∑ _ : V→Bool, (1 : ℕ) := by
    unfold weight
    apply Finset.sum_le_sum
    intro x _
    split <;> simp
  have h₂ : weight F (fun _ => (1 : ℕ)) ≤ (2 : ℕ)^Fintype.card V := by
    simpa using h
  rw [pow_succ]
  have p : 0 < (2 : ℕ)^Fintype.card V := by positivity
  omega
#print axioms linked_sharp_walk
end ETHSharpOuter.SparseDfs




