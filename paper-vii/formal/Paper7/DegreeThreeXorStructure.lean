import Paper7.DegreeThreeWiring

/-! Replacing an edge removes its parallel-edge ambiguity. New signal
edges have unique endpoints, and old uniqueness is preserved. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian
open Equiv
open scoped Classical

namespace Graph
variable {V E:Type}
def Loopless (G:Graph V E):Prop:=∀e,G.src e≠G.dst e
def UniqueEdge (G:Graph V E) (e:E):Prop:=∀f,G.src f=G.src e→G.dst f=G.dst e→f=e
end Graph

namespace XorGraph
variable {V E:Type} (G:Graph V E) (a b:E)

theorem loopless (old:G.Loopless):(graph G a b).Loopless:=by
  rintro (e|i)
  · exact fun eq=>old e.val (Sum.inl.inj eq)
  · fin_cases i <;>simp [graph,source,target]

theorem new_unique (i:Fin 14):(graph G a b).UniqueEdge (.inr i):=by
  intro e hs hd
  exact new_only G a b e i hs hd

theorem retained_unique (e:Retained a b) (old:G.UniqueEdge e.val):
    (graph G a b).UniqueEdge (.inl e):=by
  rintro (f|i) hs hd
  · exact congrArg Sum.inl (Subtype.ext (old f.val (Sum.inl.inj hs) (Sum.inl.inj hd)))
  · have bad:=new_only G a b (.inl e) i hs.symm hd.symm
    cases bad

end XorGraph

namespace Wired
variable {L:Type}
def Unique (W:Wired L) (l:L):Prop:=W.G.UniqueEdge (W.signal l)
def Duplicates (W:Wired L):Prop:=∀e f,W.G.src e=W.G.src f→W.G.dst e=W.G.dst f→
  e=f ∨ ∃l,e=W.signal l ∨ f=W.signal l

theorem step_left (W:Wired L) (p:Pair L):(W.step p).Unique p.val.1:=by
  change (XorGraph.graph W.G (W.signal p.val.1) (W.signal p.val.2)).UniqueEdge
    (XorGraph.transport (W.signal p.val.1) (W.signal p.val.2) (W.signal p.val.1))
  rw [XorGraph.transport,dif_pos rfl]
  exact XorGraph.new_unique W.G _ _ 7

theorem step_right (W:Wired L) (p:Pair L):(W.step p).Unique p.val.2:=by
  have ne:W.signal p.val.2≠W.signal p.val.1:=fun eq=>p.property (W.signal.injective eq).symm
  change (XorGraph.graph W.G (W.signal p.val.1) (W.signal p.val.2)).UniqueEdge
    (XorGraph.transport (W.signal p.val.1) (W.signal p.val.2) (W.signal p.val.2))
  rw [XorGraph.transport,dif_neg ne,dif_pos rfl]
  exact XorGraph.new_unique W.G _ _ 10

theorem step_unique (W:Wired L) (p:Pair L) (l:L) (old:W.Unique l):(W.step p).Unique l:=by
  by_cases a:l=p.val.1
  · subst l;exact W.step_left p
  by_cases b:l=p.val.2
  · subst l;exact W.step_right p
  have na:W.signal l≠W.signal p.val.1:=fun eq=>a (W.signal.injective eq)
  have nb:W.signal l≠W.signal p.val.2:=fun eq=>b (W.signal.injective eq)
  change (XorGraph.graph W.G (W.signal p.val.1) (W.signal p.val.2)).UniqueEdge
    (XorGraph.transport (W.signal p.val.1) (W.signal p.val.2) (W.signal l))
  rw [XorGraph.transport,dif_neg na,dif_neg nb]
  exact XorGraph.retained_unique W.G _ _ ⟨W.signal l,na,nb⟩ old

theorem step_duplicates (W:Wired L) (p:Pair L) (old:W.Duplicates):(W.step p).Duplicates:=by
  rintro (e|i) (f|j) hs hd
  · rcases old e.val f.val (Sum.inl.inj hs) (Sum.inl.inj hd) with eq|⟨l,eq|eq⟩
    · exact .inl (congrArg Sum.inl (Subtype.ext eq))
    · refine .inr ⟨l,.inl ?_⟩
      change Sum.inl e=XorGraph.transport _ _ (W.signal l)
      rw [←eq,XorGraph.transport,dif_neg e.property.1,dif_neg e.property.2]
    · refine .inr ⟨l,.inr ?_⟩
      change Sum.inl f=XorGraph.transport _ _ (W.signal l)
      rw [←eq,XorGraph.transport,dif_neg f.property.1,dif_neg f.property.2]
  · exact .inl (XorGraph.new_only W.G _ _ (.inl e) j hs hd)
  · exact .inl (XorGraph.new_only W.G _ _ (.inl f) i hs.symm hd.symm).symm
  · exact .inl (XorGraph.new_only W.G _ _ (.inr i) j hs hd)

theorem compiled_duplicates (W:Wired L) (ps:List (Pair L)) (old:W.Duplicates):
    (W.compile ps).Duplicates:=by
  induction ps generalizing W with
  | nil=>exact old
  | cons p ps ih=>exact ih (W.step p) (W.step_duplicates p old)

theorem compiled_unique (W:Wired L) (ps:List (Pair L)) (l:L)
    (used:W.Unique l ∨ ∃p∈ps,l=p.val.1 ∨ l=p.val.2):(W.compile ps).Unique l:=by
  induction ps generalizing W with
  | nil=>
    rcases used with h|⟨p,h,_⟩
    · exact h
    · cases h
  | cons p ps ih=>
    apply ih (W.step p)
    rcases used with old|⟨q,hq,side⟩
    · exact .inl (W.step_unique p l old)
    · rcases List.mem_cons.mp hq with eq|tail
      · subst q
        exact .inl (side.elim (fun eq=>eq ▸ W.step_left p) (fun eq=>eq ▸ W.step_right p))
      · exact .inr ⟨q,tail,side⟩

theorem compiled_simple (W:Wired L) (ps:List (Pair L)) (old:W.Duplicates)
    (coverage:∀l,∃p∈ps,l=p.val.1 ∨ l=p.val.2):
    Function.Injective (fun e=>((W.compile ps).G.src e,(W.compile ps).G.dst e)):=by
  intro e f eq
  rcases W.compiled_duplicates ps old e f (congrArg Prod.fst eq) (congrArg Prod.snd eq) with same|⟨l,side⟩
  · exact same
  · have unique:=W.compiled_unique ps l (.inr (coverage l))
    rcases side with rfl|rfl
    · exact (unique f (congrArg Prod.fst eq).symm (congrArg Prod.snd eq).symm).symm
    · exact unique e (congrArg Prod.fst eq) (congrArg Prod.snd eq)

theorem vertices (W:Wired L) (ps:List (Pair L)):
    Fintype.card (W.compile ps).V=Fintype.card W.V+8*ps.length:=by
  induction ps generalizing W with
  | nil=>simp [compile]
  | cons p ps ih=>
    change Fintype.card ((W.step p).compile ps).V= _
    rw [ih]
    have size:Fintype.card (W.step p).V=Fintype.card W.V+8:=by
      change Fintype.card (W.V⊕Fin 8)= _
      simp
    rw [size,List.length_cons]
    omega

end Wired
end Paper7.DegreeThreeHamiltonian
#print axioms Paper7.DegreeThreeHamiltonian.Wired.compiled_simple
#print axioms Paper7.DegreeThreeHamiltonian.Wired.vertices
