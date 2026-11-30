import SharpFlowerCanonicalStreamExact
import SharpFlowerActualChild
import SharpFlowerRuntimeFuel
import SharpFlowerOptimalLeaf
import Paper7.MainSparsePaths

set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.MainSparse
open ETHSharpOuter.SparseDfs

namespace CanonicalStreamExact

theorem relabel_wide_iff {n k : ℕ} (rows : List (Finset (Fin (2*n)))) :
    widthAtMost (relabelRows rows) k ↔
      ∀ C∈rows, (C : Finset (Fin (2*n))).card≤k := by
  constructor
  · intro w C mem
    have v := w _ ((relabel_mem rows C).mpr mem)
    simpa [transportClause] using v
  · intro w C mem
    let A := C.map (actualLitEquiv n).symm.toEmbedding
    have eq : transportClause (actualLitEquiv n) A=C := clause_roundtrip C
    rw [←eq] at mem ⊢
    simpa [transportClause] using w A ((relabel_mem rows A).mp mem)

theorem relabel_antichain_iff {n : ℕ} (rows : List (Finset (Fin (2*n)))) :
    antichain (relabelRows rows) ↔ ∀ C∈rows, ∀ D∈rows, ¬D ⊂ C := by
  let tr := transportClause (actualLitEquiv n)
  constructor
  · intro anti C c D d proper
    obtain ⟨sub,neq⟩ := Finset.ssubset_iff_subset_ne.mp proper
    have eq := anti (tr D) ((relabel_mem rows D).mpr d) (tr C) ((relabel_mem rows C).mpr c)
       ((transport_subset _ D C).mpr sub)
    exact neq (transport_inj _ eq)
  · intro reduced C c D d sub
    let A := C.map (actualLitEquiv n).symm.toEmbedding
    let B := D.map (actualLitEquiv n).symm.toEmbedding
    have eqA : tr A=C := clause_roundtrip C
    have eqB : tr B=D := clause_roundtrip D
    rw [←eqA] at c
    rw [←eqB] at d
    rw [←eqA,←eqB] at sub ⊢
    have s : A⊆B := (transport_subset _ A B).mp sub
    by_contra! distinct
    have natEq : A≠B := fun same=>distinct (congrArg tr same)
    exact reduced B ((relabel_mem rows B).mp d) A ((relabel_mem rows A).mp c)
      (Finset.ssubset_iff_subset_ne.mpr ⟨s,natEq⟩)

variable {k : ℕ}

theorem Legal.child_correspondence (x : Legal (k:=k)) (h : x.packet.ready)
    (split : (x.packet.positive h).good) :
    let p := (x.packet.positive h).x.winner
    let c := ((x.packet.positive h).fork split).raw.childExport
    let selected := (p.digits.target, transportClause (actualLitEquiv x.vars) (heart k p.hearth))
    relabelRows c.left=child x.form selected false ∧ relabelRows c.right=child x.form selected true := by
  intro p c selected
  have hsource := (x.packet.positive h).x.children_are_source split
  let F := transportForm (x.packet.positive h).x.scan (actualLitEquiv x.vars)
  change (relabelRows c.left=child F selected false ∧ relabelRows c.right=child F selected true) at hsource
  have same : F=x.form := x.source_form h
  rw [same] at hsource
  exact hsource

/-- Both physically produced child bitmaps remain in the canonical input
domain. This is not obtained by changing a source layout or permitting a
different branching rule. -/
theorem Legal.child_invariants (x : Legal (k:=k)) (h : x.packet.ready)
    (split : (x.packet.positive h).good) (safe : clean x.form) :
    let c := ((x.packet.positive h).fork split).raw.childExport
    (∀ L∈c.left, (L : Finset (Fin (2*x.vars))).card≤k) ∧
    (∀ L∈c.right, (L : Finset (Fin (2*x.vars))).card≤k) ∧
    (∀ C∈c.left, ∀ D∈c.left, ¬ D ⊂ C) ∧
    (∀ C∈c.right, ∀ D∈c.right, ¬ D ⊂ C) ∧
    clean (relabelRows c.left) ∧ clean (relabelRows c.right) := by
  intro c
  have opt := x.live_optimum h split
  obtain ⟨left_,right_⟩ := x.child_correspondence h split
  have wid := (relabel_wide_iff x.rows).mpr x.wide
  refine ⟨(relabel_wide_iff c.left).mp ?_,(relabel_wide_iff c.right).mp ?_,
    (relabel_antichain_iff c.left).mp ?_,(relabel_antichain_iff c.right).mp ?_,?_,?_⟩
  · rw [left_]; exact width_child wid x.mpos opt false
  · rw [right_]; exact width_child wid x.mpos opt true
  · rw [left_]; exact minimal_antichain _
  · rw [right_]; exact minimal_antichain _
  · rw [left_]; exact clean_child safe x.mpos opt false
  · rw [right_]; exact clean_child safe x.mpos opt true

theorem Legal.not_ready_terminal (x : Legal (k:=k))
    (saturated : x.fuel=0 → ∀ c H, ¬violation x.form x.M c H)
    (stop : ¬x.packet.ready) : ∀ c H, ¬violation x.form x.M c H := by
  by_cases z:x.fuel=0
  · exact saturated z
  · have noBits : true∉x.canonical.vector := fun n=>stop ⟨Nat.pos_of_ne_zero z,n⟩
    have noRows : x.rows=[] := by
      cases e:x.rows with
      | nil => rfl
      | cons C Cs =>
        have hit : C∈x.rows := by simp [e]
        obtain ⟨j,bound,hclass⟩ := rank_covers C (x.wide C hit)
        have rank : heart k ⟨j,x.canonical.slots⟩=C := hclass
        apply (noBits ?_).elim
        apply List.mem_map.mpr
        refine ⟨j,List.mem_range.mpr bound,?_⟩
        apply decide_eq_true
        change heart k ⟨j,x.canonical.slots⟩∈x.rows
        rw [rank]
        exact hit
    have empty : x.form=∅ := by simp [Legal.form,relabelRows,noRows]
    exact vacant_terminal x.M x.mpos x.form ((relabel_antichain_iff x.rows).mpr x.reduced) (Or.inl empty)

#print axioms Legal.not_ready_terminal
#print axioms Legal.child_correspondence
#print axioms Legal.child_invariants
end CanonicalStreamExact
end ETHSharpOuter.SparseDfs.Flower


