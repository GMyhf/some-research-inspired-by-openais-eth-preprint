import Paper7.DegreeThreePhysicalRelabel
import Paper7.DegreeThreeXorStructure

/-! A parallel-edge ambiguity must be witnessed by a still-pending
signal. Actual replacement eliminates its two selected witnesses. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Wired
open scoped Classical
variable {L:Type}

def Touches (W:Wired L) (ps:List (Pair L)) (e:W.E):Prop:=
  ∃p∈ps,e=W.signal p.val.1 ∨ e=W.signal p.val.2

def PendingSimple (W:Wired L) (ps:List (Pair L)):Prop:=
  ∀e f,W.G.src e=W.G.src f→W.G.dst e=W.G.dst f→
    e=f ∨ W.Touches ps e ∨ W.Touches ps f

theorem retained_touches (W:Wired L) (p:Pair L) (ps:List (Pair L))
    (e:XorGraph.Retained (W.signal p.val.1) (W.signal p.val.2))
    (old:W.Touches (p::ps) e.val):(W.step p).Touches ps (.inl e):=by
  rcases old with ⟨q,hq,side⟩
  rcases List.mem_cons.mp hq with same|tail
  · subst q
    exact False.elim (side.elim e.property.1 e.property.2)
  · refine ⟨q,tail,?_⟩
    rcases side with eq|eq
    · left
      change Sum.inl e=XorGraph.transport _ _ (W.signal q.val.1)
      rw [←eq,XorGraph.transport,dif_neg e.property.1,dif_neg e.property.2]
    · right
      change Sum.inl e=XorGraph.transport _ _ (W.signal q.val.2)
      rw [←eq,XorGraph.transport,dif_neg e.property.1,dif_neg e.property.2]

theorem step_pending (W:Wired L) (p:Pair L) (ps:List (Pair L))
    (old:W.PendingSimple (p::ps)):(W.step p).PendingSimple ps:=by
  rintro (e|i) (f|j) hs hd
  · rcases old e.val f.val (Sum.inl.inj hs) (Sum.inl.inj hd) with eq|he|hf
    · exact .inl (congrArg Sum.inl (Subtype.ext eq))
    · exact .inr (.inl (W.retained_touches p ps e he))
    · exact .inr (.inr (W.retained_touches p ps f hf))
  · exact .inl (XorGraph.new_only W.G _ _ (.inl e) j hs hd)
  · exact .inl (XorGraph.new_only W.G _ _ (.inl f) i hs.symm hd.symm).symm
  · exact .inl (XorGraph.new_only W.G _ _ (.inr i) j hs hd)

namespace Relabel
variable {A B:Wired L}
theorem touches (r:Relabel A B) (ps:List (Pair L)) (e:A.E)
    (h:A.Touches ps e):B.Touches ps (r.edge e):=by
  rcases h with ⟨q,hq,side⟩
  refine ⟨q,hq,?_⟩
  rcases side with eq|eq
  · exact .inl ((congrArg r.edge eq).trans (r.signal _))
  · exact .inr ((congrArg r.edge eq).trans (r.signal _))

theorem pending (r:Relabel A B) (ps:List (Pair L))
    (old:A.PendingSimple ps):B.PendingSimple ps:=by
  intro e f hs hd
  obtain ⟨a,rfl⟩:=r.edge.surjective e
  obtain ⟨b,rfl⟩:=r.edge.surjective f
  rw [r.source,r.source] at hs
  rw [r.target,r.target] at hd
  rcases old a b (r.vertex.injective hs) (r.vertex.injective hd) with eq|ha|hb
  · exact .inl (congrArg r.edge eq)
  · exact .inr (.inl (r.touches ps a ha))
  · exact .inr (.inr (r.touches ps b hb))
end Relabel

theorem pending_empty (W:Wired L) (old:W.PendingSimple []):
    Function.Injective (fun e=>(W.G.src e,W.G.dst e)):=by
  intro e f eq
  rcases old e f (congrArg Prod.fst eq) (congrArg Prod.snd eq) with h|⟨q,h,_⟩|⟨q,h,_⟩
  · exact h
  · cases h
  · cases h

end Paper7.DegreeThreeHamiltonian.Wired
#print axioms Paper7.DegreeThreeHamiltonian.Wired.step_pending
#print axioms Paper7.DegreeThreeHamiltonian.Wired.Relabel.pending
