import Paper7.DegreeThreePlaneOccurrence
import Paper7.DegreeThreeBaseDegree

/-! A compulsory split is cubic at its two new points and leaves every
old incidence bounded by the original one. Composing this with each
literal XOR proves total-degree three on the full occurrence crossing
construction, including unused-variable and empty inputs. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross
open scoped Classical
namespace Diamond
variable {V E:Type} (G:Graph V E) (a:E)
theorem loopless (old:G.Loopless):(graph G a).Loopless:=by
  rintro (e|i)
  · exact fun eq=>old e.val (Sum.inl.inj eq)
  · fin_cases i <;>simp [graph,src,dst]
theorem incident (v:V) (e:Edges a) (h:(graph G a).src e=.inl v ∨ (graph G a).dst e=.inl v):
    G.src (decode a e)=v ∨ G.dst (decode a e)=v:=by
  rcases e with u|i
  · exact h.elim (fun h=>.inl (Sum.inl.inj h)) (fun h=>.inr (Sum.inl.inj h))
  · fin_cases i <;>simp [graph,src,dst,decode] at h ⊢ <;>aesop
theorem incident_inj (old:G.Loopless) (v:V) (e f:Edges a)
    (he:(graph G a).src e=.inl v ∨ (graph G a).dst e=.inl v)
    (hf:(graph G a).src f=.inl v ∨ (graph G a).dst f=.inl v) (eq:decode a e=decode a f):e=f:=by
  rcases e with e|i <;>rcases f with f|j
  · exact congrArg Sum.inl (Subtype.ext eq)
  · exact (e.property eq).elim
  · exact (f.property eq.symm).elim
  · have never:=old a
    fin_cases i <;>fin_cases j <;>simp [graph,src,dst] at he hf ⊢ <;>aesop
def incidentMap (old:G.Loopless) (v:V):(graph G a).Incident (.inl v)↪G.Incident v where
  toFun e:=⟨decode a e.val,incident G a v e.val e.property⟩
  inj' e f h:=Subtype.ext (incident_inj G a old v e.val f.val e.property f.property (congrArg Subtype.val h))
def adjacent:Fin 2→Fin 3→Fin 4:=![![0,1,2],![1,2,3]]
theorem cover (v:Fin 2) (e:Edges a) (h:(graph G a).src e=.inr v ∨ (graph G a).dst e=.inr v):
    ∃j:Fin 3,(.inr (adjacent v j):Edges a)=e:=by
  rcases e with u|i
  · rcases h with h|h <;>cases h
  · fin_cases v <;>fin_cases i <;>simp [graph,src,dst] at h <;>simp only [Sum.inr.injEq] <;>decide
theorem subcubic [Finite E] (loop:G.Loopless) (old:G.Subcubic):(graph G a).Subcubic:=by
  rintro (v|v)
  · exact (Finite.card_le_of_embedding (incidentMap G a loop v)).trans (old v)
  · exact Graph.degree_cover _ _ (fun i=>.inr (adjacent v i)) (cover G a v)
end Diamond
namespace Schedule
variable {L:Type}
theorem deck_degree (W:Wired L) (track:ℕ→L) (loop:W.G.Loopless) (old:W.G.Subcubic):(k:ℕ)→
    (Series.deck W track k).G.Loopless ∧ (Series.deck W track k).G.Subcubic
  | 0=>⟨loop,old⟩
  | k+1=>by
    obtain ⟨l,d⟩:=deck_degree W track loop old k
    exact ⟨Diamond.loopless _ _ l,Diamond.subcubic _ _ l d⟩
theorem path_degree (W:Wired L) (a b:W.E) (ne:a≠b) (es:List (W.E×Bool)) (loop:W.G.Loopless) (old:W.G.Subcubic):
    (Frontier.path W a b ne es).G.Loopless ∧ (Frontier.path W a b ne es).G.Subcubic:=by
  let U:=Frontier.all W
  let tr:=fun j=>(Frontier.data es a j).1
  let D:=Series.deck U tr es.length
  obtain ⟨l,d⟩:=deck_degree U tr loop old es.length
  exact ⟨D.compile_loopless _ l,D.compile_subcubic _ l d⟩
theorem degree (W:Wired L) (rank:Wired.Pair L→ℕ) (loop:W.G.Loopless) (old:W.G.Subcubic):(ps:List (Wired.Pair L))→
    (build W rank ps).net.G.Loopless ∧ (build W rank ps).net.G.Subcubic
  | []=>⟨loop,old⟩
  | p::ps=>by
    obtain ⟨l,d⟩:=degree W rank loop old ps
    exact path_degree (build W rank ps).net _ _ _ _ l d
end Schedule
namespace Occurrence
theorem subcubic {n m:ℕ} (T:ExactTable n m):(crossed T).net.G.Loopless ∧ (crossed T).net.G.Subcubic:=
  Schedule.degree (Base.wired n m) target Base.loopless Base.subcubic (route T)
end Occurrence
end Paper7.DegreeThreeHamiltonian.PlaneCross
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Occurrence.subcubic
