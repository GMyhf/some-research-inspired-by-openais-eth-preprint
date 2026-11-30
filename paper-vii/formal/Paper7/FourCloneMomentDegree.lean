import Paper7.FourCloneMomentGraphLabels
import Mathlib.Data.Finset.Card
/-! Bounded table arity and bounded dependency counts follow from
the given cubic graph and all of its original literal occurrences.
Degree is checked without deleting duplicate endpoint incidences. -/
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open MainClonedCNF
open scoped Classical BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)
def endpoint (v:V):EndpointSlot G v→Literal G
  | .inl e=>pair_ G ⟨e.val,(Finset.mem_filter.mp e.property).1⟩ false
  | .inr e=>pair_ G ⟨e.val,(Finset.mem_filter.mp e.property).1⟩ true
def around (v:V):Finset (Literal G):={pin G v}∪Finset.univ.image (endpoint G v)∪
  Finset.univ.image (fun t:Fin 4×Bool=>cycle_ G v t.1 t.2)
omit [Fintype V] in
include regular in
theorem bounded_around (v:V):(around G v).card≤12:=by
  unfold around
  apply (Finset.card_union_le ..).trans
  have a:=Finset.card_union_le ({pin G v}:Finset (Literal G)) (Finset.univ.image (endpoint G v))
  have b:=Finset.card_image_le (f:=endpoint G v) (s:=Finset.univ)
  have c:=Finset.card_image_le (f:=fun t:Fin 4×Bool=>cycle_ G v t.1 t.2) (s:=Finset.univ)
  simp only [Finset.card_univ,endpoint_card,regular,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Finset.card_singleton] at a b c
  omega
omit [Fintype V] in
theorem surrounding (p:Literal G):p∈around G (cloneId G regular p).1:=by
  rcases p with v|p
  · simp [around,cloneId]
  · rcases p with ⟨e,b⟩|⟨v,k,b⟩
    · cases b
      · apply Finset.mem_union_left;apply Finset.mem_union_right;apply Finset.mem_image.mpr
        exact ⟨.inl ⟨e.val,Finset.mem_filter.mpr ⟨e.property,rfl⟩⟩,Finset.mem_univ _,rfl⟩
      · apply Finset.mem_union_left;apply Finset.mem_union_right;apply Finset.mem_image.mpr
        exact ⟨.inr ⟨e.val,Finset.mem_filter.mpr ⟨e.property,rfl⟩⟩,Finset.mem_univ _,rfl⟩
    · apply Finset.mem_union_right;apply Finset.mem_image.mpr
      cases b <;>exact ⟨(k,_),Finset.mem_univ _,rfl⟩
def clausePorts : Clause G→Finset (Literal G)
  | .inl v=>{pin G v}
  | .inr (.inl e)=>{pair_ G e false,pair_ G e true}
  | .inr (.inr (v,k))=>{cycle_ G v k false,cycle_ G v k true}
omit [Fintype V] in
theorem clause_bounded (j:Clause G):(clausePorts G j).card≤2:=by
  rcases j with v|j
  · simp [clausePorts]
  · rcases j with e|⟨v,k⟩ <;>apply Finset.card_le_two
omit [Fintype V] in
theorem clause_occurs (p:Literal G):p∈clausePorts G (clauseId G p):=by
  rcases p with v|p
  · simp [clauseId,clausePorts]
  · rcases p with ⟨e,b⟩|⟨v,k,b⟩ <;>cases b <;>simp [clauseId,clausePorts]
def incidence (n:Label.Site G):Finset (Wire G):=
  match n with
  |.inl p=>{(p,false),(p,true)}
  |.inr (.inl u)=>(around G u.1).image (fun p=>(p,false))
  |.inr (.inr j)=>(clausePorts G j).image (fun p=>(p,true))
omit [Fintype V] in
theorem incident (e:Wire G):e∈incidence G (.inl e.1) ∧ e∈incidence G (.inr (owner G regular e)):=by
  rcases e with ⟨p,b⟩
  constructor
  · cases b <;>simp [incidence]
  · cases b
    · exact Finset.mem_image.mpr ⟨p,surrounding G regular p,rfl⟩
    · exact Finset.mem_image.mpr ⟨p,clause_occurs G p,rfl⟩
omit [Fintype V] in
include regular in
theorem degree_bound (n:Label.Site G):(incidence G n).card≤12:=by
  rcases n with p|v
  · exact (Finset.card_le_two (a:=(p,false)) (b:=(p,true))).trans (by decide)
  · rcases v with u|j
    · exact Finset.card_image_le.trans (bounded_around G regular u.1)
    · exact Finset.card_image_le.trans ((clause_bounded G j).trans (by decide))
end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.degree_bound
