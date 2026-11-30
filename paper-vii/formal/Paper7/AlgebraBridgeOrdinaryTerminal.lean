import Paper7.AlgebraBridgeOrdinaryCycleScan

/-! The full graph-only cycle test is a single ordinary polynomial
file computation. It includes tiny enumeration, disconnected-zero
certificates, every edge candidate and the complete recursive engine. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers
open PermissionBridgeReach PermissionBridgeCycles PermissionBridgeBrute

namespace ReachQuery
def selfEndpoint (p:ReachQuery):Endpoint:=⟨p.graph.n,⟨p.graph,p.root,p.root⟩,le_rfl⟩
def cycleCount (p:ReachQuery):ℕ:=(tours p.graph.edge p.root).card
def terminal (p:ReachQuery):Option ℕ:=
  if p.graph.n≤6 then some p.cycleCount
  else if component (shadow p.graph.edge) p.root=Finset.univ then p.scanned
  else some 0

theorem self_file:Computes raw (fun p=>p.selfEndpoint.raw):=by
  have src:Computes raw raw:=(copy raw).computes
  exact src.first.first.both (src.first.both (src.second.both src.second))

theorem cycle_fits (p:ReachQuery):p.cycleCount<2^width p.graph.n:=by
  apply factorial_fits (le_refl p.graph.n)
  simpa only [Fintype.card_perm,Fintype.card_fin] using Finset.card_le_univ (tours p.graph.edge p.root)

theorem tiny_file:Computes (fun p:{p:ReachQuery//p.graph.n≤6}=>p.val.raw)
    (fun p=>reply (width p.val.graph.n) (some p.val.cycleCount)):=by
  let s:=fun p:{p:ReachQuery//p.graph.n≤6}=>p.val.raw
  let q:=fun p:{p:ReachQuery//p.graph.n≤6}=>(⟨p.val.graph,p.val.root,p.val.root⟩:ArcQuery)
  have src:Computes s s:=(copy s).computes
  have query:Computes s (fun p=>(q p).raw):=src.first.both (src.second.both src.second)
  have small (p:{p:ReachQuery//p.graph.n≤6}):(q p).graph.n≤6:=p.property
  have count:=Tiny.original_cycles s q small query
  have dim:N s (fun p=>p.val.graph.n):=src.first.first
  have w:N s (fun p=>width p.val.graph.n):=plus (mul dim (plus dim (const s 2))) (const s 2)
  have word:=Words.nat_word s (fun p=>width p.val.graph.n)
    (fun p=>(tours (q p).graph.edge (q p).first).card) (fun p=>p.val.cycle_fits) w count
  apply ((constant s [true]).computes.append word).congr
  intro p
  simp only [reply,Option.isSome_some,Option.getD_some,Int.cast_natCast,List.cons_append,List.nil_append,q,cycleCount]

theorem terminal_file:Computes raw (fun p=>reply (width p.graph.n) p.terminal):=by
  let flag:=fun p:ReachQuery=>decide (p.graph.n≤6)
  have small:Computes raw (fun p=>[flag p]):=by
    apply (negate (lt_ (const raw 6) (copy raw).computes.first.first)).congr
    intro p
    apply congrArg (fun b=>[b])
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,flag,decide_eq_true_eq,not_lt]
  have zero:=self_file.then_ (Endpoint.zero_reply.reindex selfEndpoint)
  have big:Computes (fun p:{p:ReachQuery//flag p=false}=>p.val.raw)
      (fun p=>reply (width p.val.graph.n) p.val.terminal):=by
    apply (Loops.choose connected scanned_file zero |>.reindex Subtype.val).congr
    intro p
    have h:¬p.val.graph.n≤6:=of_decide_eq_false p.property
    dsimp only [Function.comp_apply]
    simp only [terminal,if_neg h,decide_eq_true_eq]
    split_ifs <;>rfl
  have little:Computes (fun p:{p:ReachQuery//flag p=true}=>p.val.raw)
      (fun p=>reply (width p.val.graph.n) p.val.terminal):=by
    let code:=fun p:{p:ReachQuery//flag p=true}=>(⟨p.val,of_decide_eq_true p.property⟩:{p:ReachQuery//p.graph.n≤6})
    apply (tiny_file.reindex code).congr
    intro p
    have h:p.val.graph.n≤6:=of_decide_eq_true p.property
    simp only [code,terminal,if_pos h,Function.comp_apply]
  exact cases_file raw _ flag small big little

theorem terminal_sound (p:ReachQuery) (k:ℕ) (yes:p.terminal=some k):
    k=Nat.card (Cycles p.graph.edge):=by
  unfold terminal at yes
  split at yes
  · exact (Option.some.inj yes).symm.trans (cycle_count p.graph.edge p.root)
  · rename_i large
    split at yes
    · exact p.scanned_sound (by omega) k yes
    · rename_i broken
      obtain ⟨x,out⟩:=not_forall.mp (fun all=>broken (Finset.eq_univ_of_forall all))
      letI:=disconnected p.graph.edge p.root x out
      exact (Option.some.inj yes).symm.trans (by simp)

theorem terminal_complete (p:ReachQuery) (u v:Fin p.graph.n) (present:p.graph.edge u v=true)
    (level:Fin p.graph.n→ℕ) (law:PermissionBridgeLayout.Shape (delete p.graph.edge u v) level)
    (varies:∃b,level b≠level v):p.terminal=some (Nat.card (Cycles p.graph.edge)):=by
  have accepted:∃k,p.terminal=some k:=by
    unfold terminal
    split
    · exact ⟨_,rfl⟩
    · split
      · exact p.scanned_complete u v present level law varies
      · exact ⟨0,rfl⟩
  obtain ⟨k,yes⟩:=accepted
  exact yes.trans (congrArg some (p.terminal_sound k yes))

end ReachQuery
end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.ReachQuery.terminal_file
#print axioms Paper7.PermissionBridgeOrdinary.ReachQuery.terminal_complete
