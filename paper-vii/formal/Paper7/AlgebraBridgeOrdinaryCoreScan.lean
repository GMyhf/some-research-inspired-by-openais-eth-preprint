import Paper7.AlgebraBridgeOrdinaryCoreCandidate
import Paper7.AlgebraBridgeOrdinaryWordScan

/-! Physically examine every directed candidate in the original
row-major order and retain its first accepted one-query plan. The
whole process receives only the original graph and numerical budget. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary.CorePlan
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers
open PermissionBridgeQuery (Plan arity)

theorem optional_packed (N:ℕ) (p:Option Plan):
    optionalWord N p=WordScan.packed (p.map (word N)):=by cases p <;>rfl

structure Source where
  base:ReachQuery
  limit:ℕ

namespace Source
def raw (p:Source):Word:=pair (tally p.limit) p.base.raw
def candidate (p:Source) (e:Fin p.base.graph.n×Fin p.base.graph.n):Limited:=⟨⟨p.base,e.1,e.2⟩,p.limit⟩
def scanned (p:Source):Option Plan:=
  (PermissionBridgeFind.pairs (Fin p.base.graph.n)).findSome? (fun e=>(p.candidate e).selected)
def candidates (p:Source):WordScan where
  source:=p.raw
  n:=p.base.graph.n*p.base.graph.n
  positive:=Nat.mul_pos (Nat.zero_lt_of_lt p.base.root.isLt) (Nat.zero_lt_of_lt p.base.root.isLt)
  w:=20*(p.base.graph.n+1)^2
  value:=fun i=>((p.candidate (finProdFinEquiv.symm i)).selected).map (word p.base.graph.n)
  bounded:=by
    intro i v h
    cases eq:(p.candidate (finProdFinEquiv.symm i)).selected with
    | none=>rw [eq] at h;cases h
    | some q=>
      have same:word p.base.graph.n q=v:=by simpa only [eq,Option.map_some,Option.some.injEq] using h
      rw [←same]
      exact word_size p.base.graph.n q ((p.candidate (finProdFinEquiv.symm i)).selected_bound q eq).2.1

private theorem find_map {α β γ:Type} (l:List α) (g:α→β) (f:β→Option γ):
    (l.map g).findSome? f=l.findSome? (f∘g):=by
  induction l with
  | nil=>rfl
  | cons a l ih=>cases h:f (g a) <;>simp [List.findSome?,h,ih]

private theorem find_values {α β γ:Type} (l:List α) (f:α→Option β) (g:β→γ):
    l.findSome? (fun x=>(f x).map g)=(l.findSome? f).map g:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>cases h:f a <;>simp [List.findSome?,h,ih]

theorem scan_order (p:Source):
    (List.finRange p.candidates.n).findSome? p.candidates.value=p.scanned.map (word p.base.graph.n):=by
  rw [scanned,pairs_fin,find_map]
  exact find_values _ _ _

theorem candidates_file:Computes raw (fun p=>p.candidates.raw):=by
  have src:Computes raw raw:=(copy raw).computes
  have dim:N raw (fun p=>p.base.graph.n):=src.second.first.first
  have cap:N raw (fun p=>20*(p.base.graph.n+1)^2):=by
    apply (mul (const raw 20) (mul (plus dim (const raw 1)) (plus dim (const raw 1)))).congr
    intro p
    simp only [pow_two]
  exact src.both ((mul dim dim).both cap)

theorem candidate_file:Computes (WordScan.query candidates)
    (fun p=>WordScan.packed ((candidates p.1).value p.2)):=by
  let src:=WordScan.query candidates
  have file:Computes src src:=(copy src).computes
  have original_:Computes src (fun p=>p.1.raw):=file.first.first
  have dim:N src (fun p=>p.1.base.graph.n):=original_.second.first.first
  have ix:N src (fun p=>p.2.val):=file.second
  let point:=fun p:WordScan.Live candidates=>finProdFinEquiv.symm p.2
  have positive (p:WordScan.Live candidates):0<p.1.base.graph.n:=Nat.zero_lt_of_lt p.1.base.root.isLt
  have row:N src (fun p=>(point p).1.val):=quot ix dim positive
  have col:N src (fun p=>(point p).2.val):=rem_ ix dim positive
  have input:Computes src (fun p=>(p.1.candidate (point p)).raw):=
    original_.first.both (original_.second.both (row.both col))
  apply (input.then_ (Limited.original.reindex (fun p:WordScan.Live candidates=>p.1.candidate (point p)))).congr
  intro p
  exact optional_packed _ _

theorem scanned_file:Computes raw (fun p=>optionalWord p.base.graph.n p.scanned):=by
  apply (candidates_file.then_ (WordScan.original candidates candidate_file)).congr
  intro p
  rw [scan_order,←optional_packed]

theorem scanned_bound (p:Source) (q:Plan) (yes:p.scanned=some q):
    arity q≤p.limit ∧ arity q≤p.base.graph.n ∧ q.factor≤p.base.graph.n.factorial:=by
  obtain ⟨e,_,he⟩:=List.exists_of_findSome?_eq_some yes
  exact (p.candidate e).selected_bound q he

theorem scanned_sound (p:Source) (large:3≤p.base.graph.n) (q:Plan) (yes:p.scanned=some q):
    PermissionBridgeQuery.answer q PermissionBridgeQuery.value=Nat.card (PermissionBridgeCycles.Cycles p.base.graph.edge):=by
  obtain ⟨e,_,he⟩:=List.exists_of_findSome?_eq_some yes
  exact (p.candidate e).sound large q he

theorem scanned_complete (p:Source) (u v:Fin p.base.graph.n) (present:p.base.graph.edge u v=true)
    (level:Fin p.base.graph.n→ℕ) (bad:Fin p.base.graph.n→Bool)
    (law:PermissionBridgeMarked.Partial (PermissionBridgeReach.delete p.base.graph.edge u v) level bad)
    (varies:∃b,level b≠level v) (budget:PermissionBridgeMarked.mass bad≤p.limit):∃q,p.scanned=some q:=by
  obtain ⟨q,hq⟩:=(p.candidate (u,v)).complete present level bad law varies budget
  cases h:p.scanned with
  | some r=>exact ⟨r,rfl⟩
  | none=>
    have absent:=List.findSome?_eq_none_iff.mp h (u,v) (PermissionBridgeFind.mem_pairs (u,v))
    rw [hq] at absent
    cases absent

end Source
end Paper7.PermissionBridgeOrdinary.CorePlan
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.Source.scanned_file
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.Source.scanned_complete
