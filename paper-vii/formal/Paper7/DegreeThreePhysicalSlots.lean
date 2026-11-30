import Paper7.DegreeThreePhysicalUpdate
import Paper7.DegreeThreeWiring

/-! The active slots of the expanded file are exactly the genuine edge
objects of the mathematical XOR replacement. Unused old slots have no
preimage. This correspondence also identifies both ordered endpoints. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PhysicalGraph
open scoped Classical
abbrev Active (G:PhysicalGraph):={e:Fin G.M//G.active e=true}
def named (G:PhysicalGraph) (h:G.Sound) (l:Fin G.L):G.Active:=⟨G.signal l,h.2 l⟩
def wired (G:PhysicalGraph) (h:G.Sound):Wired (Fin G.L) where
  V:=Fin G.N
  E:=G.Active
  vertexType:=inferInstance
  edgeType:=inferInstance
  G:=G.graph
  signal:=⟨G.named h,fun _ _ eq=>h.1 (congrArg Subtype.val eq)⟩

namespace Job
variable (p:Job) (h:p.G.Sound)
abbrev leftLive:=p.G.named h p.u
abbrev rightLive:=p.G.named h p.v
abbrev Edges:=XorGraph.Edges (p.leftLive h) (p.rightLive h)
def numbered:(p.Edges h)→Fin p.G.M⊕Fin 14
  | .inl e=>.inl e.val.val
  | .inr j=>.inr j
def address (e:p.Edges h):Fin (p.G.M+14):=finSumFinEquiv (p.numbered h e)

theorem active_address (e:p.Edges h):p.update.active (p.address h e)=true:=by
  rcases e with e|j
  · have a:e.val.val≠p.a:=fun eq=>e.property.1 (Subtype.ext eq)
    have b:e.val.val≠p.b:=fun eq=>e.property.2 (Subtype.ext eq)
    change p.update.active (finSumFinEquiv (.inl e.val.val))=true
    rw [(p.retained e.val.val).2.2]
    simp [e.val.property,a,b]
  · exact (p.fresh j).2.2

def slot (e:p.Edges h):p.update.Active:=⟨p.address h e,p.active_address h e⟩

theorem slot_inj:Function.Injective (p.slot h):=by
  intro e f eq
  have x:p.numbered h e=p.numbered h f:=finSumFinEquiv.injective (congrArg Subtype.val eq)
  rcases e with e|j <;>rcases f with f|k
  · change Sum.inl (β:=Fin 14) e.val.val=Sum.inl f.val.val at x
    exact congrArg Sum.inl (Subtype.ext (Subtype.ext (Sum.inl.inj x)))
  · cases x
  · cases x
  · exact congrArg Sum.inr (Sum.inr.inj x)

theorem slot_onto:Function.Surjective (p.slot h):=by
  intro t
  let k:=finSumFinEquiv.symm t.val
  have eq:finSumFinEquiv k=t.val:=Equiv.apply_symm_apply ..
  cases tag:k with
  | inl e=>
    rw [tag] at eq
    have good:p.update.active (finSumFinEquiv (.inl e))=true:=eq ▸ t.property
    rw [(p.retained e).2.2] at good
    simp only [Bool.and_eq_true,decide_eq_true_eq] at good
    let old:p.G.Active:=⟨e,good.1.1⟩
    have a:old≠p.leftLive h:=fun same=>good.1.2 (congrArg Subtype.val same)
    have b:old≠p.rightLive h:=fun same=>good.2 (congrArg Subtype.val same)
    exact ⟨.inl ⟨old,a,b⟩,Subtype.ext eq⟩
  | inr j=>
    rw [tag] at eq
    exact ⟨.inr j,Subtype.ext eq⟩

def edgeEquiv:p.Edges h≃p.update.Active:=Equiv.ofBijective (p.slot h) ⟨p.slot_inj h,p.slot_onto h⟩
def mathGraph:=XorGraph.graph p.G.graph (p.leftLive h) (p.rightLive h)

theorem source_slot (e:p.Edges h):
    p.update.graph.src (p.edgeEquiv h e)=finSumFinEquiv ((p.mathGraph h).src e):=by
  rcases e with e|j
  · exact (p.retained e.val.val).1
  · exact (p.fresh j).1
theorem target_slot (e:p.Edges h):
    p.update.graph.dst (p.edgeEquiv h e)=finSumFinEquiv ((p.mathGraph h).dst e):=by
  rcases e with e|j
  · exact (p.retained e.val.val).2.1
  · exact (p.fresh j).2.1

theorem signal_slot (l:Fin p.G.L):
    (p.edgeEquiv h (XorGraph.transport (p.leftLive h) (p.rightLive h) (p.G.named h l))).val=p.update.signal l:=by
  change p.address h (XorGraph.transport _ _ _)=finSumFinEquiv (p.signalSum l)
  by_cases a:p.G.signal l=p.a
  · have same:p.G.named h l=p.leftLive h:=Subtype.ext a
    rw [XorGraph.transport,dif_pos same,signalSum,if_pos a];rfl
  · have ne:p.G.named h l≠p.leftLive h:=fun eq=>a (congrArg Subtype.val eq)
    by_cases b:p.G.signal l=p.b
    · have same:p.G.named h l=p.rightLive h:=Subtype.ext b
      rw [XorGraph.transport,dif_neg ne,dif_pos same,signalSum,if_neg a,if_pos b];rfl
    · have far:p.G.named h l≠p.rightLive h:=fun eq=>b (congrArg Subtype.val eq)
      rw [XorGraph.transport,dif_neg ne,dif_neg far,signalSum,if_neg a,if_neg b];rfl

include h in
theorem sound:p.update.Sound:=by
  constructor
  · intro l k eq
    apply h.1
    change (p.G.named h l).val=(p.G.named h k).val
    apply congrArg Subtype.val
    apply (XorGraph.signalEmbedding (p.leftLive h) (p.rightLive h)).injective
    apply (p.edgeEquiv h).injective
    apply Subtype.ext
    exact (p.signal_slot h l).trans (eq.trans (p.signal_slot h k).symm)
  · intro l
    rw [←p.signal_slot h l]
    exact (p.edgeEquiv h (XorGraph.transport _ _ _)).property

end Job
end Paper7.DegreeThreeHamiltonian.PhysicalGraph
#print axioms Paper7.DegreeThreeHamiltonian.PhysicalGraph.Job.edgeEquiv
#print axioms Paper7.DegreeThreeHamiltonian.PhysicalGraph.Job.sound
