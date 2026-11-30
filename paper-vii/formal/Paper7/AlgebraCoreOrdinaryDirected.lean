import Paper7.AlgebraCoreOrdinaryLoop
import Paper7.AlgebraPermissionCoreEmbedding

/-! Start the embedding from the original directed forbidden arcs and
directed degree-three core. Symmetric avoidance matrices are printed
by the actual ordinary shadow program. Original incident-degree bounds
imply the required symmetric row bounds. -/
noncomputable section
namespace Paper7.PermissionCoreOrdinary
open Finset Equiv PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files
open PermissionSecretTour PermissionPureVertices PermissionRepairVertices
open scoped Classical

structure Directed where
  host:GraphFile
  core:GraphFile
  arena:Finset (Fin host.n)
  first:Fin host.n
  last:Fin host.n
  degree:ℕ
  first_inside:first∈arena
  core_no_loop:∀x,core.edge x x=false
  core_degree:∀x,(univ.filter (fun y=>core.shadow.edge x y=true)).card≤3
  host_degree:∀x∈arena,(univ.filter (fun y=>host.shadow.edge x y=true)).card≤degree
  room:core.n+2+4*degree≤arena.card

namespace Directed
def raw (p:Directed):Word:=pair p.host.raw
  (pair p.core.raw (pair (table (fun v=>decide (v∈p.arena)))
    (pair (tally p.first.val) (pair (tally p.last.val) (tally p.degree)))))

def problem (p:Directed):Problem:=
  ⟨p.host.shadow,p.core.shadow,p.arena,p.first,p.last,p.degree,p.first_inside,
    fun x y=>by simp only [GraphFile.shadow,PermissionBridgeReach.shadow,Bool.or_comm],
    fun x y=>by simp only [GraphFile.shadow,PermissionBridgeReach.shadow,Bool.or_comm],
    fun x=>by simp only [GraphFile.shadow,PermissionBridgeReach.shadow,p.core_no_loop,Bool.false_or],
    p.core_degree,p.host_degree,p.room⟩

theorem problem_file:Computes raw (fun p=>p.problem.raw):=by
  have src:Computes raw raw:=(copy raw).computes
  have host:=src.first.then_ (GraphFile.shadow_file.reindex Directed.host)
  have core:=src.second.first.then_ (GraphFile.shadow_file.reindex Directed.core)
  exact host.both (core.both src.second.second)

theorem original:Computes raw (fun p=>(Embedding.result p.problem).raw):=
  problem_file.then_ (Embedding.original.reindex problem)

def injection (p:Directed):Fin p.core.n↪Fin p.host.n:=Embedding.injection p.problem

theorem placed (p:Directed) (x:Fin p.core.n):
    p.injection x∈p.arena ∧ p.injection x≠p.first ∧ p.injection x≠p.last ∧
      p.host.edge p.first (p.injection x)=false:=by
  have h:=Embedding.placed p.problem x
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  exact (Bool.or_eq_false_iff.mp h.2.2.2).1

theorem avoids (p:Directed) (x y:Fin p.core.n) (edge:p.core.edge x y=true):
    p.host.edge (p.injection x) (p.injection y)=false:=by
  have yes:p.problem.core.edge x y=true:=by
    simp only [problem,GraphFile.shadow,PermissionBridgeReach.shadow,edge,Bool.true_or]
  exact (Bool.or_eq_false_iff.mp (Embedding.avoids p.problem x y yes)).1

end Directed

namespace Arcs
def graph {n:ℕ} (F:Finset (Arc (Fin n))):GraphFile:=⟨n,fun x y=>decide (banned F x y)⟩

theorem shadow_degree {n:ℕ} (F:Finset (Arc (Fin n))) (x:Fin n):
    (univ.filter (fun y=>(graph F).shadow.edge x y=true)).card≤degree F x:=by
  apply (card_le_card (show univ.filter (fun y=>(graph F).shadow.edge x y=true)⊆neighbours F x from ?_)).trans
    (neighbours_card F x)
  intro y hy
  apply neighbours_cover F x y
  simpa only [graph,GraphFile.shadow,PermissionBridgeReach.shadow,Bool.or_eq_true,decide_eq_true_eq]
    using (mem_filter.mp hy).2

def input {N m:ℕ} (F:Finset (Arc (Fin N))) (J:Finset (Arc (Fin m)))
    (R:Finset (Fin N)) (A D:Fin N) (d:ℕ) (start:A∈R)
    (degreeR:∀v∈R,degree F v≤d) (degreeJ:∀v,degree J v≤3)
    (room:m+2+4*d≤R.card):Directed:=
  ⟨graph F,graph J,R,A,D,d,start,
    fun x=>by simp only [graph,PermissionCoreEmbedding.loopless J x,decide_false],
    fun x=>(shadow_degree J x).trans (degreeJ x),
    fun x hx=>(shadow_degree F x).trans (degreeR x hx),room⟩

theorem placed {N m:ℕ} (F:Finset (Arc (Fin N))) (J:Finset (Arc (Fin m)))
    (R:Finset (Fin N)) (A D:Fin N) (d:ℕ) (start:A∈R)
    (degreeR:∀v∈R,degree F v≤d) (degreeJ:∀v,degree J v≤3)
    (room:m+2+4*d≤R.card) (x:Fin m):
    let p:=input F J R A D d start degreeR degreeJ room
    p.injection x∈R ∧ p.injection x≠A ∧ p.injection x≠D ∧ ¬banned F A (p.injection x):=by
  dsimp only
  have h:=(input F J R A D d start degreeR degreeJ room).placed x
  exact ⟨h.1,h.2.1,h.2.2.1,of_decide_eq_false h.2.2.2⟩

theorem avoids {N m:ℕ} (F:Finset (Arc (Fin N))) (J:Finset (Arc (Fin m)))
    (R:Finset (Fin N)) (A D:Fin N) (d:ℕ) (start:A∈R)
    (degreeR:∀v∈R,degree F v≤d) (degreeJ:∀v,degree J v≤3)
    (room:m+2+4*d≤R.card) (x y:Fin m) (edge:banned J x y):
    let p:=input F J R A D d start degreeR degreeJ room
    ¬banned F (p.injection x) (p.injection y):=by
  exact of_decide_eq_false ((input F J R A D d start degreeR degreeJ room).avoids x y (decide_eq_true edge))

end Arcs
end Paper7.PermissionCoreOrdinary
#print axioms Paper7.PermissionCoreOrdinary.Directed.original
#print axioms Paper7.PermissionCoreOrdinary.Arcs.avoids
