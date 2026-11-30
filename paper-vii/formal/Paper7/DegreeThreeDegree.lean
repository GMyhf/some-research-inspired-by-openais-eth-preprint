import Paper7.DegreeThreeXorStructure
import Mathlib.Data.Finite.Card

/-! Total incident degree is counted on actual named edges. The two
replaced loopless edges each keep exactly one incidence at every old
endpoint, while every new vertex has only three incident edges. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian
open scoped Classical

namespace Graph
variable {V E:Type}
def Incident (G:Graph V E) (v:V):={e:E//G.src e=v ∨ G.dst e=v}
instance (G:Graph V E) (v:V) [Finite E]:Finite (G.Incident v):=by
  unfold Incident
  infer_instance
def Degree (G:Graph V E) (v:V):ℕ:=Nat.card (G.Incident v)
def Subcubic (G:Graph V E):Prop:=∀v,G.Degree v≤3

theorem degree_cover (G:Graph V E) (v:V) (c:Fin 3→E)
    (covers:∀e,G.src e=v ∨ G.dst e=v→∃i,c i=e):G.Degree v≤3:=by
  let f:G.Incident v→Fin 3:=fun e=>Classical.choose (covers e.val e.property)
  have exact_ (e:G.Incident v):c (f e)=e.val:=Classical.choose_spec (covers e.val e.property)
  have inj:Function.Injective f:=by
    intro e g eq
    apply Subtype.ext
    exact (exact_ e).symm.trans ((congrArg c eq).trans (exact_ g))
  exact (Finite.card_le_of_embedding ⟨f,inj⟩).trans (by simp)

end Graph
namespace XorGraph
variable {V E:Type} (G:Graph V E) (a b:E)

def oldDecode:Edges a b→E
  | .inl e=>e.val
  | .inr i=>if i=2 ∨ i=3 then b else a

theorem old_incident (v:V) (e:Edges a b)
    (h:(graph G a b).src e=.inl v ∨ (graph G a b).dst e=.inl v):
    G.src (oldDecode a b e)=v ∨ G.dst (oldDecode a b e)=v:=by
  rcases e with e|i
  · exact h.elim (fun h=>.inl (Sum.inl.inj h)) (fun h=>.inr (Sum.inl.inj h))
  · fin_cases i <;>simp [graph,source,target,oldDecode] at h ⊢ <;>aesop

theorem new_decode (i:Fin 14):oldDecode a b (.inr i)=a ∨ oldDecode a b (.inr i)=b:=by
  simp only [oldDecode]
  split_ifs <;>simp

theorem old_injective (loop:G.Loopless) (different:a≠b) (v:V)
    (e f:Edges a b)
    (he:(graph G a b).src e=.inl v ∨ (graph G a b).dst e=.inl v)
    (hf:(graph G a b).src f=.inl v ∨ (graph G a b).dst f=.inl v)
    (eq:oldDecode a b e=oldDecode a b f):e=f:=by
  rcases e with e|i <;>rcases f with f|j
  · exact congrArg Sum.inl (Subtype.ext eq)
  · rcases new_decode a b j with hj|hj
    · exact False.elim (e.property.1 (eq.trans hj))
    · exact False.elim (e.property.2 (eq.trans hj))
  · rcases new_decode a b i with hi|hi
    · exact False.elim (f.property.1 (eq.symm.trans hi))
    · exact False.elim (f.property.2 (eq.symm.trans hi))
  · have ha:=loop a
    have hb:=loop b
    fin_cases i <;>fin_cases j <;>simp [graph,source,target,oldDecode] at he hf eq ⊢ <;>aesop

def oldEmbedding (loop:G.Loopless) (different:a≠b) (v:V):
    (graph G a b).Incident (.inl v)↪G.Incident v where
  toFun e:=⟨oldDecode a b e.val,old_incident G a b v e.val e.property⟩
  inj':=by
    intro e f eq
    exact Subtype.ext (old_injective G a b loop different v e.val f.val e.property f.property
      (congrArg Subtype.val eq))

def newIncident:Fin 8→Fin 3→Fin 14:=
  ![![0,4,6],![3,4,5],![6,7,8],![5,8,10],![7,9,12],![9,10,11],![1,12,13],![2,11,13]]

theorem new_cover (v:Fin 8) (e:Edges a b)
    (h:(graph G a b).src e=.inr v ∨ (graph G a b).dst e=.inr v):
    ∃i:Fin 3,(Sum.inr (newIncident v i):Edges a b)=e:=by
  rcases e with e|j
  · rcases h with h|h <;>cases h
  · fin_cases v <;>fin_cases j <;>simp [graph,source,target] at h <;>
      simp only [Sum.inr.injEq] <;>decide

theorem subcubic [Finite E] (loop:G.Loopless) (different:a≠b) (old:G.Subcubic):
    (graph G a b).Subcubic:=by
  rintro (v|v)
  · exact (Finite.card_le_of_embedding (oldEmbedding G a b loop different v)).trans (old v)
  · exact Graph.degree_cover _ _ (fun i=>.inr (newIncident v i)) (new_cover G a b v)

end XorGraph
end Paper7.DegreeThreeHamiltonian
#print axioms Paper7.DegreeThreeHamiltonian.XorGraph.subcubic
