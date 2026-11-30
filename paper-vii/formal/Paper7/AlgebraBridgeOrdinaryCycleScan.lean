import Paper7.AlgebraBridgeOrdinaryCandidate
import Paper7.AlgebraBridgeOrdinaryReplyScan

/-! Generate and examine every directed edge candidate in the
original row-major order, from a single graph file. The scan retains
its first exact reply and charges every real candidate computation. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

namespace ReachQuery
def candidate (p:ReachQuery) (e:Fin p.graph.n×Fin p.graph.n):Candidate:=⟨p,e.1,e.2⟩
def candidates (p:ReachQuery):ReplyScan where
  source:=p.raw
  n:=p.graph.n*p.graph.n
  positive:=Nat.mul_pos (Nat.zero_lt_of_lt p.root.isLt) (Nat.zero_lt_of_lt p.root.isLt)
  w:=width p.graph.n
  value:=fun i=>(p.candidate (finProdFinEquiv.symm i)).answer

def scanned (p:ReachQuery):Option ℕ:=
  (PermissionBridgeFind.pairs (Fin p.graph.n)).findSome? (fun e=>(p.candidate e).answer)

private theorem find_map {α β:Type} (l:List α) (g:α→β) (f:β→Option ℕ):
    (l.map g).findSome? f=l.findSome? (f∘g):=by
  induction l with
  | nil=>rfl
  | cons a l ih=>cases h:f (g a) <;>simp [List.findSome?,h,ih]

theorem scan_order (p:ReachQuery):(List.finRange p.candidates.n).findSome? p.candidates.value=p.scanned:=by
  rw [scanned,pairs_fin,find_map]
  rfl

theorem candidates_file:Computes raw (fun p=>p.candidates.raw):=by
  have src:Computes raw raw:=(copy raw).computes
  have dim:N raw (fun p=>p.graph.n):=src.first.first
  have bits:N raw (fun p=>width p.graph.n):=plus (mul dim (plus dim (const raw 2))) (const raw 2)
  exact src.both ((mul dim dim).both bits)

theorem candidate_file:Computes (ReplyScan.query candidates)
    (fun p=>reply (candidates p.1).w ((candidates p.1).value p.2)):=by
  let src:=ReplyScan.query candidates
  have file:Computes src src:=(copy src).computes
  have original_:Computes src (fun p=>p.1.raw):=file.first.first
  have dim:N src (fun p=>p.1.graph.n):=original_.first.first
  have ix:N src (fun p=>p.2.val):=file.second
  let point:=fun p:ReplyScan.Live candidates=>finProdFinEquiv.symm p.2
  have positive (p:ReplyScan.Live candidates):0<p.1.graph.n:=Nat.zero_lt_of_lt p.1.root.isLt
  have row:N src (fun p=>(point p).1.val):=quot ix dim positive
  have col:N src (fun p=>(point p).2.val):=rem_ ix dim positive
  exact (original_.both (row.both col)).then_
    (Candidate.original.reindex (fun p:ReplyScan.Live candidates=>p.1.candidate (point p)))

theorem scanned_file:Computes raw (fun p=>reply (width p.graph.n) p.scanned):=
  (candidates_file.then_ (ReplyScan.original candidates candidate_file)).congr
    (fun p=>congrArg (reply (width p.graph.n)) (scan_order p))

theorem scanned_sound (p:ReachQuery) (large:3≤p.graph.n) (k:ℕ) (yes:p.scanned=some k):
    k=Nat.card (PermissionBridgeCycles.Cycles p.graph.edge):=
  PermissionBridgeTerminal.find_sound _ _ (fun e c h=>(p.candidate e).sound large c h) _ k yes

theorem scanned_complete (p:ReachQuery) (u v:Fin p.graph.n) (present:p.graph.edge u v=true)
    (level:Fin p.graph.n→ℕ) (law:PermissionBridgeLayout.Shape (PermissionBridgeReach.delete p.graph.edge u v) level)
    (varies:∃b,level b≠level v):∃k,p.scanned=some k:=by
  obtain ⟨k,hk⟩:=(p.candidate (u,v)).complete present level law varies
  exact PermissionBridgeCoverage.contains _ _ (u,v) k (PermissionBridgeFind.mem_pairs (u,v)) hk

end ReachQuery
end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.ReachQuery.scanned_file
#print axioms Paper7.PermissionBridgeOrdinary.ReachQuery.scanned_complete
