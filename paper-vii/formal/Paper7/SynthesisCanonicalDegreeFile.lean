import Paper7.AlgebraBridgeOrdinaryBridge

/-! A single ordinary machine tests both exact degrees and directed
reachability in a selected matrix. Each purported neighbour is read
from the physical graph file; there is no supplied tour or path. -/
noncomputable section
namespace Paper7.Synthesis.CanonicalDecision
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers PermissionBridgeOrdinary
open scoped BigOperators Classical

theorem sum_one {n:ℕ} (f:Fin n→Bool):
    (∑i,if f i then (1:ℕ) else 0)=1↔∃!i,f i=true:=by
  rw [Finset.sum_boole];simp only [Nat.cast_id];rw [Finset.card_eq_one]
  constructor
  · rintro ⟨i,eq⟩
    have h (j:Fin n):f j=true↔j=i:=by
      have t:=Finset.ext_iff.mp eq j;simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton] using t
    exact ⟨i,(h _).mpr rfl,fun j p=>(h j).mp p⟩
  · rintro ⟨i,hi,unique⟩;refine ⟨i,?_⟩;ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨unique j,fun eq=>eq ▸ hi⟩

abbrev Vertex:=Σp:ReachQuery,Fin p.graph.n
def vertexFile (u:Vertex):Word:=pair u.1.raw (tally u.2.val)
abbrev Probe:=Σu:Vertex,Fin u.1.graph.n
def probeFile (u:Probe):Word:=pair (vertexFile u.1) (tally u.2.val)
def side (forward:Bool) (v:Vertex) (j:Fin v.1.graph.n):Bool:=
  if forward then v.1.graph.edge v.2 j else v.1.graph.edge j v.2

theorem access (forward:Bool):Computes probeFile (fun u=>[side forward u.1 u.2]):=by
  have src:Computes probeFile probeFile:=(copy probeFile).computes
  have g:Computes probeFile (fun p=>p.1.1.graph.raw):=src.first.first.first
  have i:N probeFile (fun p=>p.1.2.val):=src.first.second
  have j:N probeFile (fun p=>p.2.val):=src.second
  cases forward with
  | true=>exact GraphFile.read_edge probeFile (fun p=>p.1.1.graph) g (fun p=>p.1.2) Sigma.snd i j
  | false=>exact GraphFile.read_edge probeFile (fun p=>p.1.1.graph) g Sigma.snd (fun p=>p.1.2) j i

theorem row (forward:Bool):Computes vertexFile (fun p=>[decide (∃!j,side forward p j=true)]):=by
  let v:=fun (x:Vertex) (j:ℕ)=>bitNat (extended (side forward x) j)
  have one:N probeFile (fun p=>v p.1 p.2.val):=by
    apply (chooseN (access forward) (const probeFile 1) (const probeFile 0)).congr
    intro p;simp only [v,extended_at,bitNat]
  have total:=Loops.sum vertexFile (fun p:Vertex=>p.1.graph.n) v (fun p=>Nat.zero_lt_of_lt p.2.isLt)
    (copy vertexFile).computes.first.first.first one
  apply (equals total (const vertexFile 1)).congr
  intro p;apply congrArg (fun b:Bool=>[b]);apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq]
  rw [←Fin.sum_univ_eq_sum_range,←sum_one]
  have same:(∑i:Fin p.1.graph.n,v p i.val)=∑i:Fin p.1.graph.n,if side forward p i then 1 else 0:=by
    apply Finset.sum_congr rfl;intro i _;simp [v,extended_at,bitNat]
  rw [same]

def rows (forward:Bool) (q:ReachQuery):Prop:=∀i:Fin q.graph.n,∃!j,side forward ⟨q,i⟩ j=true

theorem degrees (forward:Bool):Computes ReachQuery.raw (fun p=>[decide (rows forward p)]):=by
  have dim:N ReachQuery.raw (fun p=>p.graph.n):=(copy _).computes.first.first
  let f:=fun (p:ReachQuery)(i:Fin p.graph.n)=>decide (∃!j,side forward ⟨p,i⟩ j=true)
  have tab:=table_write ReachQuery.raw (fun p:ReachQuery=>p.graph.n) f dim (row forward)
  apply (table_every (fun p:ReachQuery=>p.graph.n) f dim tab).congr
  intro q;apply congrArg (fun b:Bool=>[b]);apply Bool.eq_iff_iff.mpr;simp only [f,decide_eq_true_eq,rows]

def accepts (q:ReachQuery):Prop:=rows true q ∧ rows false q ∧ ∀v,v∈PermissionBridgeReach.component q.graph.edge q.root

theorem decided:Computes ReachQuery.raw (fun p=>[decide (accepts p)]):=by
  have dim:N ReachQuery.raw (fun p=>p.graph.n):=(copy _).computes.first.first
  have reach:=table_every (fun p:ReachQuery=>p.graph.n)
    (fun p i=>decide (i∈PermissionBridgeReach.component p.graph.edge p.root)) dim ReachQuery.original
  apply (and_ (degrees true) (and_ (degrees false) reach)).congr
  intro p;simp only [accepts,decide_eq_true_eq,Bool.decide_and]

end Paper7.Synthesis.CanonicalDecision
#print axioms Paper7.Synthesis.CanonicalDecision.decided
