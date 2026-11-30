import Paper7.DegreeThreeWiring
import Paper7.GlobalParitySortedCycle

/-! A change of vertex and edge names preserving the endpoints and
every public signal transports the actual named tours, their used-edge
values, and any list of exclusive-or constraints. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Wired
open Equiv
open scoped Classical
variable {L:Type}
structure Relabel (A B:Wired L) where
  vertex:A.V≃B.V
  edge:A.E≃B.E
  source:∀e,B.G.src (edge e)=vertex (A.G.src e)
  target:∀e,B.G.dst (edge e)=vertex (A.G.dst e)
  signal:∀l,edge (A.signal l)=B.signal l
namespace Relabel
variable {A B C:Wired L}
def refl_ (A:Wired L):Relabel A A:=⟨Equiv.refl _,Equiv.refl _,fun _=>rfl,fun _=>rfl,fun _=>rfl⟩
def trans (r:Relabel A B) (s:Relabel B C):Relabel A C where
  vertex:=r.vertex.trans s.vertex
  edge:=r.edge.trans s.edge
  source e:=(s.source _).trans (congrArg s.vertex (r.source e))
  target e:=(s.target _).trans (congrArg s.vertex (r.target e))
  signal l:=(congrArg s.edge (r.signal l)).trans (s.signal l)
def symm (r:Relabel A B):Relabel B A where
  vertex:=r.vertex.symm
  edge:=r.edge.symm
  source e:=by apply r.vertex.injective;rw [←r.source,apply_symm_apply,apply_symm_apply]
  target e:=by apply r.vertex.injective;rw [←r.target,apply_symm_apply,apply_symm_apply]
  signal l:=by apply r.edge.injective;rw [apply_symm_apply,r.signal]

def forward (r:Relabel A B) (t:A.G.Tour):B.G.Tour where
  next:=r.vertex.permCongr t.next
  edge:=fun v=>r.edge (t.edge (r.vertex.symm v))
  source v:=by rw [r.source,t.source,apply_symm_apply]
  target v:=by rw [r.target,t.target,permCongr_apply]
  spanning:=GlobalParitySortedCycle.relabel _ _ t.spanning

def tours (r:Relabel A B):A.G.Tour≃B.G.Tour where
  toFun:=r.forward
  invFun:=r.symm.forward
  left_inv t:=by
    apply Graph.Tour.ext;funext v
    change r.edge.symm (r.edge (t.edge (r.vertex.symm (r.vertex v))))=t.edge v
    simp only [symm_apply_apply]
  right_inv t:=by
    apply Graph.Tour.ext;funext v
    change r.edge (r.edge.symm (t.edge (r.vertex (r.vertex.symm v))))=t.edge v
    simp only [apply_symm_apply]

theorem uses (r:Relabel A B) (t:A.G.Tour) (e:A.E):(r.tours t).Uses (r.edge e)↔t.Uses e:=by
  change r.edge (t.edge (r.vertex.symm (B.G.src (r.edge e))))=r.edge e ↔ _
  rw [r.source,symm_apply_apply,r.edge.injective.eq_iff]
  rfl
theorem mark (r:Relabel A B) (t:A.G.Tour) (l:L):(r.tours t).Uses (B.signal l)↔t.Uses (A.signal l):=by
  rw [←r.signal l];exact r.uses t _
theorem constraint (r:Relabel A B) (t:A.G.Tour) (p:Pair L):B.Constraint p (r.tours t)↔A.Constraint p t:=by
  unfold Constraint XorGraph.Exclusive
  rw [r.mark t p.val.1,r.mark t p.val.2]
def solutions (r:Relabel A B) (ps:List (Pair L)):A.Solutions ps≃B.Solutions ps:=
  Equiv.subtypeEquiv r.tours (fun t=>⟨fun good p mem=>(r.constraint t p).mpr (good p mem),
    fun good p mem=>(r.constraint t p).mp (good p mem)⟩)
end Relabel
end Paper7.DegreeThreeHamiltonian.Wired
#print axioms Paper7.DegreeThreeHamiltonian.Wired.Relabel.tours
#print axioms Paper7.DegreeThreeHamiltonian.Wired.Relabel.solutions
