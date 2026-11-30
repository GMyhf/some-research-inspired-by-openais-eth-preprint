import Paper7.DegreeThreePlaneLineTails
import Paper7.DegreeThreePlaneDeckTails
import Paper7.DegreeThreePlanePassage

/-! A public crossing stage consumes exactly its finite list of old
compulsory arcs. Every earlier name has an injective real continuation
on the required side and four fresh, compulsory directed tracks are
published for subsequent crossings. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Frontier
open scoped Classical
variable {L M:Type}
def all (W:Wired L):Wired W.E:=⟨W.V,W.E,W.vertexType,W.edgeType,W.G,Function.Embedding.refl _⟩
def data {E:Type} (es:List (E×Bool)) (base:E) (i:ℕ):E×Bool:=es[i]?.getD (base,false)
theorem data_at {E:Type} (es:List (E×Bool)) (base:E) (i:ℕ) (hi:i<es.length):data es base i=es[i]:=by
  simp only [data,List.getElem?_eq_getElem hi,Option.getD_some]
def path (W:Wired L) (a b:W.E) (ne:a≠b) (es:List (W.E×Bool)):Wired (Series.Labels W.E es.length):=
  Passage.output (all W) (fun j=>(data es a j).1) a b ne es.length

structure Links (W:Wired L) (N:Wired M) (a b:W.E) where
  tours:{z:W.G.Tour//XorGraph.Exclusive W.G a b z}≃N.G.Tour
  extent:W.E↪N.E
  beam:Fin 4↪N.E
  separate:∀e j,extent e≠beam j
  tail:∀t e,(tours t).Uses (extent e) ↔ t.val.Uses e
  exposed:∀(t:N.G.Tour) i,t.Uses (beam i)

def original (W:Wired L) (a b:W.E) (ne:a≠b) (es:List (W.E×Bool)) (front back:Bool)
    (hard:∀v∈es,∀z:W.G.Tour,z.Uses v.1):Links W (path W a b ne es) a b:=by
  let U:=all W
  let tr:=fun j=>(data es a j).1
  let R:=DeckTails.build U tr (fun j=>(data es a j).2) es.length (by
    intro i hi t;change t.Uses ((data es a i).1)
    rw [data_at es a i hi];exact hard _ (List.getElem_mem hi) t)
  let d:=Series.deck U tr es.length
  let ps:=Passage.line es.length a b ne
  have nonempty:ps≠[]:=by
    intro eq;have h:=congrArg List.length eq
    change (List.ofFn _).length=0 at h;rw [List.length_ofFn] at h;omega
  let S:=LineTails.nonempty d front back ps nonempty
  refine {
    tours:=Passage.solved U tr R.toResult a b ne
    extent:=R.extent.trans S.extent
    beam:=S.beam
    separate:=fun e=>S.separate (R.extent e)
    exposed:=S.exposed
    tail:=?_}
  intro z e
  exact (S.tail (Passage.beforeCompile U tr R.toResult a b ne z) (R.extent e)).trans (R.tail (z.val,Passage.painted U a z.val) e)

theorem size (W:Wired L) (a b:W.E) (ne:a≠b) (es:List (W.E×Bool)):
    Fintype.card (path W a b ne es).V=Fintype.card W.V+10*es.length+8:=
  Passage.vertices (all W) _ a b ne es.length
end Paper7.DegreeThreeHamiltonian.PlaneCross.Frontier
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Frontier.original
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Frontier.size
