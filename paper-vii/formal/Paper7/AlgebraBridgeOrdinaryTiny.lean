import Paper7.AlgebraBridgeOrdinaryFinite
import Paper7.AlgebraPermissionBridgeBrute

/-! The six-vertex base cases are one fixed ordinary finite dispatch
table over the complete actual graph and endpoint files. It prints
the exact finite-permutation count. No spanning certificate is read. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary.Tiny
open NativeDfsControl NativeDfsControl.Files MainUniform.Numbers

abbrev Case:=Σn:Fin 7,(Fin n.val→Fin n.val→Bool)×Fin n.val×Fin n.val
def query (p:Case):ArcQuery:=⟨⟨p.1.val,p.2.1⟩,p.2.2.1,p.2.2.2⟩
def raw (p:Case):Word:=(query p).raw
def paths (p:Case):ℕ:=
  (PermissionBridgeBrute.paths (query p).graph.edge (query p).first (query p).second).card
def cycles (p:Case):ℕ:=
  (PermissionBridgeBrute.tours (query p).graph.edge (query p).first).card

theorem query_injective:Function.Injective query:=by
  rintro ⟨n,e,a,d⟩ ⟨m,f,b,c⟩ h
  have nm:n=m:=Fin.ext (congrArg (fun p:ArcQuery=>p.graph.n) h)
  subst m
  have ef:e=f:=by cases h;rfl
  subst f
  have ab:a=b:=by cases h;rfl
  subst b
  have dc:d=c:=by cases h;rfl
  subst c;rfl

theorem raw_injective:Function.Injective raw:=arc_raw_injective.comp query_injective

theorem path_file:N raw paths:=(finite_file raw (fun p=>tally (paths p)) raw_injective).computes
theorem cycle_file:N raw cycles:=(finite_file raw (fun p=>tally (cycles p)) raw_injective).computes

def code (p:ArcQuery) (small:p.graph.n≤6):Case:=
  ⟨⟨p.graph.n,by omega⟩,p.graph.edge,p.first,p.second⟩

theorem original_paths {α:Type} (s:α→Word) (p:α→ArcQuery) (small:∀x,(p x).graph.n≤6)
    (src:Computes s (fun x=>(p x).raw)):
    N s (fun x=>(PermissionBridgeBrute.paths (p x).graph.edge (p x).first (p x).second).card):=
  src.then_ (path_file.reindex (fun x=>code (p x) (small x)))

theorem original_cycles {α:Type} (s:α→Word) (p:α→ArcQuery) (small:∀x,(p x).graph.n≤6)
    (src:Computes s (fun x=>(p x).raw)):
    N s (fun x=>(PermissionBridgeBrute.tours (p x).graph.edge (p x).first).card):=
  src.then_ (cycle_file.reindex (fun x=>code (p x) (small x)))

theorem paths_bound (p:Case):paths p≤720:=by
  have cap:=Finset.card_le_univ (PermissionBridgeBrute.paths (query p).graph.edge (query p).first (query p).second)
  rw [Fintype.card_perm,Fintype.card_fin] at cap
  have small:(query p).graph.n≤6:=by change p.1.val≤6;have:=p.1.isLt;omega
  exact cap.trans ((Nat.factorial_le small).trans (by decide))

end Paper7.PermissionBridgeOrdinary.Tiny
#print axioms Paper7.PermissionBridgeOrdinary.Tiny.original_paths
#print axioms Paper7.PermissionBridgeOrdinary.Tiny.original_cycles
