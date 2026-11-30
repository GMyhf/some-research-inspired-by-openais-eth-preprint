import Paper7.MatchingPermutation

/-! Named-edge Hamiltonian tours distinguish the two initial parallel
variable arcs. The final graph will be proved simple before forgetting
edge names. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian
open Equiv Equiv.Perm
open scoped Classical

structure Graph (V E:Type) where
  src:E→V
  dst:E→V

namespace Graph
variable {V E:Type} (G:Graph V E)

structure Tour where
  next:Perm V
  edge:V→E
  source:∀v,G.src (edge v)=v
  target:∀v,G.dst (edge v)=next v
  spanning:next.IsCycleOn Set.univ

namespace Tour
variable {G}
@[ext] theorem ext {p q:G.Tour} (eq:p.edge=q.edge):p=q:=by
  cases p with
  | mk pn pe ps pt pc=>
    cases q with
    | mk qn qe qs qt qc=>
      dsimp only at eq
      cases eq
      have same:pn=qn:=by
        ext v
        exact (pt v).symm.trans (qt v)
      cases same
      rfl

def Uses (p:G.Tour) (e:E):Prop:=p.edge (G.src e)=e

theorem uses_iff (p:G.Tour) (v:V) (e:E):p.edge v=e ↔ G.src e=v ∧ p.Uses e:=by
  constructor
  · intro eq
    have src:G.src e=v:=eq ▸ p.source v
    refine ⟨src,?_⟩
    change p.edge (G.src e)=e
    rw [src]
    exact eq
  · rintro ⟨src,eq⟩
    change p.edge (G.src e)=e at eq
    rwa [src] at eq

theorem used_target (p:G.Tour) (e:E) (used:p.Uses e):p.next (G.src e)=G.dst e:=by
  rw [←p.target,used]

end Tour

instance [Finite V] [Finite E]:Finite G.Tour:=
  Finite.of_injective (fun p:G.Tour=>p.edge) (fun _ _ eq=>Tour.ext eq)

noncomputable instance [Fintype V] [Fintype E]:Fintype G.Tour:=Fintype.ofFinite _

def Supported:={f:Perm V // f.IsCycleOn Set.univ ∧ MatchingPermutation.Allowed G.src G.dst f}

def forget (p:G.Tour):G.Supported:=⟨p.next,p.spanning,fun v=>⟨p.edge v,p.source v,p.target v⟩⟩

def restore (p:G.Supported):G.Tour where
  next:=p.val
  edge v:=(p.property.2 v).choose
  source v:=(p.property.2 v).choose_spec.1
  target v:=(p.property.2 v).choose_spec.2
  spanning:=p.property.1

theorem restored (simple:Function.Injective (fun e=>(G.src e,G.dst e))) (p:G.Tour):
    G.restore (G.forget p)=p:=by
  apply Tour.ext
  funext v
  apply simple
  exact Prod.ext ((G.restore _).source v |>.trans (p.source v).symm)
    ((G.restore _).target v |>.trans (p.target v).symm)

def simple_equiv (simple:Function.Injective (fun e=>(G.src e,G.dst e))):G.Tour≃G.Supported where
  toFun:=G.forget
  invFun:=G.restore
  left_inv:=G.restored simple
  right_inv _:=rfl

end Graph
end Paper7.DegreeThreeHamiltonian
#print axioms Paper7.DegreeThreeHamiltonian.Graph.simple_equiv
