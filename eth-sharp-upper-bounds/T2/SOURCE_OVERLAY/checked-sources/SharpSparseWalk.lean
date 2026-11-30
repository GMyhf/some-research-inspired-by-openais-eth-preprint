import SharpSparseDispatch
import Paper7.NativeDfsStateOriginal

namespace ETHSharpOuter.SparseDfs
open Paper7 Paper7.NativeDfsControl
open Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (mask size)
open ETHSharpOuter.PhysicalGreedy (spent_mono)

/-- A single fixed machine follows the actual search-produced event trace.
Each visited node searches once; only visited leaves invoke the supplied
counting machine. Inputs contain neither a node budget nor an event menu. -/
theorem physical_walk (H : Decider) (h₀ : Fin H.k) (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a C c B b K k : ℕ,
    ∀ n (states : ℕ→Word) (events : ℕ→Event) (searchT searchW leafT leafW : ℕ→ℕ) (bit : ℕ→Bool),
    bit 0=false → bit n=true →
    (∀ j<n,bit j=false ∧ (events j).result=bit (j+1)::states (j+1) ∧
      FileCall.Returns H h₀ (Fields.word (false::states j)) (Fields.word (events j).wire) (searchT j) (searchW j) ∧
      (∀ l, events j=.inr l →
        FileCall.Returns D d (Fields.word l.request) (Fields.word (mask l.add.width l.add.leaf)) (leafT j) (leafW j))) →
    let price := fun j => A*((events j).payload.length+1)^a
    let extra := fun j => match events j with
      | .inl g => B*(g.input.length+1)^b
      | .inr l => C*(l.input.length+(mask l.add.width l.add.leaf).length+1)^c
    let visits := fun j => searchT j+1+price j+extra j+(if (events j).tag then leafT j else 0)
    let rooms := fun j => max (searchW j) (price j+extra j+(if (events j).tag then leafW j else 0))
    let fixed := K*((states 0).length+(states n).length+1)^k
    ∃ u≤fixed+spent states visits n,
      FileCall.Returns Z o (Fields.word (states 0)) (Fields.word (states n)) u
        (max fixed (spaceAt states rooms n)) := by
  obtain ⟨M,m,A,a,C,c,B,b,step_⟩ := search_then_event H h₀ D d
  obtain ⟨Z,o,K,k,loop_⟩ := original M m
  refine ⟨Z,o,A,a,C,c,B,b,K,k,?_⟩
  intro n states events searchT searchW leafT leafW bit initial final_ legal
  let price := fun j => A*((events j).payload.length+1)^a
  let extra := fun j => match events j with
      | .inl g => B*(g.input.length+1)^b
      | .inr l => C*(l.input.length+(mask l.add.width l.add.leaf).length+1)^c
  let visits := fun j => searchT j+1+price j+extra j+(if (events j).tag then leafT j else 0)
  let rooms := fun j => max (searchW j) (price j+extra j+(if (events j).tag then leafW j else 0))
  have each (j : ℕ) (hj : j<n) : ∃ u≤visits j,
      FileCall.Returns M m (Fields.word (false::states j))
        (Fields.word (bit (j+1)::states (j+1))) u (rooms j) := by
    obtain ⟨_,result,search,leaf⟩ := legal j hj
    simpa only [visits,rooms,price,extra,result] using step_ _ _ _ _ _ _ search leaf
  classical
  let cost (j : ℕ) := if h : j<n then (each j h).choose else 0
  have cert : Runs M m n states cost rooms bit := by
    refine ⟨initial,final_,?_⟩
    intro j hj
    exact ⟨(legal j hj).1,by simpa only [cost,dif_pos hj] using (each j hj).choose_spec.2⟩
  obtain ⟨u,hu,ret⟩ := loop_ n states cost rooms bit cert
  refine ⟨u,hu.trans (Nat.add_le_add_left (spent_mono _ ?_) _),ret⟩
  intro j hj
  simpa only [cost,dif_pos hj] using (each j hj).choose_spec.1

#print axioms physical_walk
end ETHSharpOuter.SparseDfs
