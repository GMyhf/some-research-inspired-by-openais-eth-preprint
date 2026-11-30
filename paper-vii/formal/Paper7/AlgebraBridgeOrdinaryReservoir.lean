import Paper7.AlgebraBridgeOrdinaryPermissions
import Paper7.AlgebraPermissionBridgeBlocks

/-! The original graph-only terminal accepts a ring of arbitrary small blocks,
long paths split at their successive edges, and unrestricted complete endpoint
reservoirs. The hidden labels certify the input family; only the numbered sign
array is supplied to the ordinary program. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open Finset PermissionBridgeReach PermissionBridgeCycles PermissionBridgeLayout

/-- The possible internal arcs of one completely enabled path reservoir. -/
structure Reservoir {V : Type} {n : ℕ} (G : Graph V) (group : V → Fin (n+2))
    (start ends : Fin (n+2) → V) (i : Fin (n+2)) : Prop where
  entry : ∀ x, group x=i → G x (start i)=false
  exit : ∀ y, group y=i → G (ends i) y=false
  enabled : ∀ x y, group x=i → group y=i → x≠y → x≠ends i → y≠start i →
    (x≠start i ∨ y≠ends i) → G x y=true

private def Reservoir.layer {V : Type} [DecidableEq V] {n : ℕ} {G : Graph V}
    {group : V → Fin (n+2)} {start ends : Fin (n+2) → V} {i : Fin (n+2)}
    (b : Reservoir G group start ends i) : Layer G (PermissionBridgeBlocks.label group) i.val := by
  refine ⟨fun x=>decide (x=start i),fun x=>decide (x=ends i),?_,?_,?_⟩
  · intro x y hx _ hy
    exact of_decide_eq_true hy ▸ b.entry x (Fin.ext hx)
  · intro x y _ hy hx
    exact of_decide_eq_true hx ▸ b.exit y (Fin.ext hy)
  · intro x y hx hy ne first last one
    simp only [decide_eq_false_iff_not] at first last one
    exact b.enabled x y (Fin.ext hx) (Fin.ext hy) ne first last one

namespace ReachQuery

theorem block_ring_complete {n : ℕ} (q : ReachQuery) (group : Fin q.graph.n → Fin (n+2))
    (start ends : Fin (n+2) → Fin q.graph.n)
    (atStart : ∀i,group (start i)=i) (atEnd : ∀i,group (ends i)=i)
    (links : ∀x y,q.graph.edge x y=true → group x=group y ∨
      (x=ends (group x) ∧ y=start (group y) ∧ group y=finRotate (n+2) (group x)))
    (connect : q.graph.edge (ends (Fin.last (n+1))) (start 0)=true)
    (blocks : ∀i,(univ.filter (fun x=>group x=i)).card≤6 ∨
      Reservoir q.graph.edge group start ends i) :
    q.terminal=some (Nat.card (Cycles q.graph.edge)) := by
  let u:=ends (Fin.last (n+1))
  let v:=start 0
  let lab:=PermissionBridgeBlocks.label group
  apply q.terminal_complete u v connect lab
  · refine ⟨PermissionBridgeBlocks.threshold q.graph.edge group start ends links,?_⟩
    intro j
    by_cases bound:j<n+2
    · let i:Fin (n+2):=⟨j,bound⟩
      have same (x:Fin q.graph.n):lab x=j ↔ group x=i := ⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩
      rcases blocks i with small|full
      · left
        simpa only [PermissionBridgeLayout.Small,same] using small
      · right
        exact ⟨PermissionBridgeBlocks.layer q.graph.edge group start ends atStart atEnd j full.layer⟩
    · left
      have none:univ.filter (fun x=>lab x=j)=∅:=by
        apply filter_false_of_mem
        intro x _ eq
        exact bound (eq ▸ (group x).isLt)
      simp only [PermissionBridgeLayout.Small,none,card_empty,Nat.zero_le]
  · exact ⟨start (Fin.last (n+1)),by simp [lab,PermissionBridgeBlocks.label,v,atStart]⟩

end ReachQuery

theorem PermissionFile.block_ring_complete {n : ℕ} (p : PermissionFile) (large : 2≤p.d+1)
    (group : Fin (p.d+1) → Fin (n+2)) (start ends : Fin (n+2) → Fin (p.d+1))
    (atStart : ∀i,group (start i)=i) (atEnd : ∀i,group (ends i)=i)
    (links : ∀x y,p.graph.edge x y=true → group x=group y ∨
      (x=ends (group x) ∧ y=start (group y) ∧ group y=finRotate (n+2) (group x)))
    (connect : p.graph.edge (ends (Fin.last (n+1))) (start 0)=true)
    (blocks : ∀i,(univ.filter (fun x=>group x=i)).card≤6 ∨
      Reservoir p.graph.edge group start ends i) :
    p.query.terminal=some (CopyCuts.countCNF p.root p.signs) := by
  have accepted:=p.query.block_ring_complete group start ends atStart atEnd links connect blocks
  exact accepted.trans (congrArg some (p.counted large _ accepted))

/-- Exact bit bound on every accepted intermediate subproblem, including
products, which are themselves exact path counts in that same induced graph. -/
theorem Endpoint.answer_bits (p:Endpoint) (k:ℕ) (yes:p.answer=some k):
    k.size≤p.total*Nat.clog 2 (p.total+2)+1 := by
  have count : k≤p.query.graph.n.factorial := by
    rw [p.answer_sound k yes]
    simpa only [Endpoint.count,Fintype.card_perm,Fintype.card_fin] using
      Finset.card_le_univ (PermissionBridgeBrute.paths p.query.graph.edge p.query.first p.query.second)
  have ceil : p.total≤2^Nat.clog 2 (p.total+2) :=
    (Nat.le_add_right p.total 2).trans (Nat.le_pow_clog (by decide) _)
  have major : k≤2^(p.total*Nat.clog 2 (p.total+2)) := by
    rw [Nat.mul_comm, pow_mul]
    exact (((count.trans (Nat.factorial_le p.bounded)).trans (Nat.factorial_le_pow _)).trans
      (Nat.pow_le_pow_left ceil _))
  apply Nat.size_le.mpr
  exact major.trans_lt (Nat.pow_lt_pow_right (by decide:1<2) (Nat.lt_succ_self _))

end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.ReachQuery.block_ring_complete
#print axioms Paper7.PermissionBridgeOrdinary.PermissionFile.block_ring_complete
#print axioms Paper7.PermissionBridgeOrdinary.Endpoint.answer_bits
