import Paper7.WordMemorySortCircuit

/-! Numerical registers of the standard-library cached comparator AIG.
The projection keeps all declarations and its actual (possibly partial)
cache. Each fresh cache update changes only its observed declaration. -/
namespace Paper7.WordSimulation.Bitonic.PublicAIG
open Std Std.Sat
variable {α : Type} [DecidableEq α] [Hashable α]

structure Graph (α : Type) where
  nodes : Array (AIG.Decl α)
  cache : AIG.Decl α→Option ℕ
abbrev Pin:=ℕ×Bool
def pin {G : AIG α} (r : G.Ref):Pin:=(r.gate,r.invert)
def graph (G : AIG α):Graph α:=⟨G.decls,fun d=>G.cache.val[d]?⟩
def output (e : AIG.Entrypoint α):Graph α×Pin:=(graph e.aig,pin e.ref)
def Graph.push (g : Graph α) (d : AIG.Decl α):Graph α:=⟨g.nodes.push d,Function.update g.cache d (some g.nodes.size)⟩
def Graph.const_ (g : Graph α) (p : Pin):Option Bool:=
  match g.nodes[p.1]? with | some .false=>some p.2 | _=>none
def decl (l r : Pin):AIG.Decl α:=.gate (.mk l.1 l.2) (.mk r.1 r.2)

theorem constant_ (G : AIG α) (r : G.Ref):(graph G).const_ (pin r)=G.getConstant r:=by
  rcases r with ⟨i,b,h⟩;simp only [Graph.const_,graph,pin,Array.getElem?_eq_getElem h,AIG.getConstant]
  cases G.decls[i] <;>rfl

theorem push_view (ds : Array (AIG.Decl α)) (c : AIG.Cache α ds) (d : AIG.Decl α) (hd z co hd' z' co'):
    graph (⟨ds.push d,c.insert ds d,hd',z',co'⟩:AIG α)=
      (graph (⟨ds,c,hd,z,co⟩:AIG α)).push d:=by
  apply (Graph.mk.injEq ..).mpr;refine ⟨rfl,?_⟩;funext j
  change (c.insert ds d).val[j]?=(Function.update (fun a=>c.val[a]?) d (some ds.size)) j
  simp only [AIG.Cache.insert,HashMap.getElem?_insert,beq_iff_eq,Function.update_apply]
  by_cases same:j=d
  · subst j;simp
  · simp [same,Ne.symm same]

theorem lookup (G : AIG α) (d : AIG.Decl α):
    (G.cache.get? d).map (fun h=>h.idx)=(graph G).cache d:=by
  unfold AIG.Cache.get?
  split <;>simp_all [graph]

theorem no_const (G : AIG α) (r : G.Ref) (non:G.decls[r.gate]'r.hgate≠.false):G.getConstant r=none:=by
  rcases r with ⟨i,b,h⟩;unfold AIG.getConstant;cases d:G.decls[i] <;>simp_all

def Graph.gateOrdered (g : Graph α) (l r : Pin):Graph α×Pin:=
  let d:=decl l r
  match g.cache d with
  | some i=>(g,(i,false))
  | none=>match g.const_ l,g.const_ r with
    | some false,_ | _,some false=>(g,(0,false))
    | some true,_=>(g,r)
    | _,some true=>(g,l)
    | none,none=>if l.1=r.1 then (g,if l.2=r.2 then l else (0,false))
      else (g.push d,(g.nodes.size,false))
def Graph.andGate (g : Graph α) (l r : Pin):Graph α×Pin:=
  if l.1<r.1 then g.gateOrdered l r else g.gateOrdered r l

end Paper7.WordSimulation.Bitonic.PublicAIG
#print axioms Paper7.WordSimulation.Bitonic.PublicAIG.push_view
