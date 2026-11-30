import Paper7.DegreeThreePlaneGridLocal
import Paper7.DegreeThreePlaneOccurrence
import Paper7.DegreeThreeInitialNumbers

/-! Stable slots describe every live edge and every vertex of every
partial graph, including the intermediate parallel arcs. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric
open PlaneCross
open scoped Classical
variable {L:Type} {W:Wired L} {C:Code L}
structure Full (R:View W C):Prop where
  vertices:∀u,u<C.n→∃x,R.v x=u
  edges:∀u,u<C.m→C.active u=true→∃e,R.e e=u

theorem appended_full {A:Type} {k n:ℕ} {f:A→ℕ} (h:∀i,i<n→∃a,f a=i):
    ∀i,i<n+k→∃x:A⊕Fin k,appended n f x=i:=by
  intro i cap;by_cases old:i<n
  · obtain ⟨a,e⟩:=h i old;exact ⟨.inl a,e⟩
  · exact ⟨.inr ⟨i-n,by omega⟩,show n+(i-n)=i by omega⟩

theorem full_all {R:View W C} (f:Full R):Full (allView R):=⟨f.vertices,f.edges⟩
theorem full_xor {R:View W C} (h:Full R) (p:Wired.Pair L):Full (xorView R p) where
  vertices:=appended_full h.vertices
  edges:=by
    intro i cap on_
    by_cases old:i<C.m
    · change (if i<C.m then C.active i && decide (i≠C.mark p.val.1) && decide (i≠C.mark p.val.2) else _)=true at on_
      rw [if_pos old] at on_
      simp only [Bool.and_eq_true,decide_eq_true_eq] at on_
      obtain ⟨e,eq⟩:=h.edges i old on_.1.1
      have a:e≠W.signal p.val.1:=fun z=>on_.1.2 (eq.symm.trans ((congrArg R.e z).trans (R.mark _).symm))
      have b:e≠W.signal p.val.2:=fun z=>on_.2 (eq.symm.trans ((congrArg R.e z).trans (R.mark _).symm))
      exact ⟨.inl ⟨e,a,b⟩,eq⟩
    · change i<C.m+14 at cap
      exact ⟨.inr ⟨i-C.m,by omega⟩,show C.m+(i-C.m)=i by omega⟩
theorem full_diamond {R:View W C} (h:Full R) (l:L):Full (diamondView R l) where
  vertices:=appended_full h.vertices
  edges:=by
    intro i cap on_
    by_cases old:i<C.m
    · change (if i<C.m then C.active i && decide (i≠C.mark l) else _)=true at on_
      rw [if_pos old] at on_
      simp only [Bool.and_eq_true,decide_eq_true_eq] at on_
      obtain ⟨e,eq⟩:=h.edges i old on_.1
      have ne:e≠W.signal l:=fun z=>on_.2 (eq.symm.trans ((congrArg R.e z).trans (R.mark _).symm))
      exact ⟨.inl ⟨e,ne⟩,eq⟩
    · change i<C.m+4 at cap
      exact ⟨.inr ⟨i-C.m,by omega⟩,show C.m+(i-C.m)=i by omega⟩
theorem full_deck {R:View W C} (h:Full R) (tracks:ℕ→L) (k:ℕ):Full (deckView R tracks k):=by
  induction k with
  | zero=>exact h
  | succ k ih=>exact full_diamond ih _
theorem full_compiled {R:View W C} (h:Full R) (pairs:List (Wired.Pair L)):Full (compileView R pairs):=by
  induction pairs generalizing W C with
  | nil=>exact h
  | cons p ps ih=>exact ih (full_xor h p)

structure Presentation {L:Type} (W:Wired L) where
  code:Code L
  view:View W code
  full:Full view

namespace Presentation
def path (P:Presentation W) (a b:W.E) (ne:a≠b) (es:List (W.E×Bool)):
    Presentation (Frontier.path W a b ne es):=by
  let tracks:=fun j=>(Frontier.data es a j).1
  let R:=deckView (allView P.view) tracks es.length
  let line:=Passage.line es.length a b ne
  exact ⟨compileCode _ line,compileView R line,full_compiled (full_deck (full_all P.full) _ _) line⟩
def stage {T:Wired L} {ps:List (Wired.Pair L)} (s:Growing.State T ps) (P:Presentation s.net)
    (p:Wired.Pair L) (xs:List (Fin ps.length)):Presentation (Growing.add s p xs).net:=
  path P (Growing.signals s p).val.1 (Growing.signals s p).val.2 (Growing.signals s p).property (Growing.across s xs)

def schedule (P:Presentation W) (rank:Wired.Pair L→ℕ):(ps:List (Wired.Pair L))→Presentation (Schedule.build W rank ps).net
  | []=>P
  | p::ps=>stage (Schedule.build W rank ps) (schedule P rank ps) p (Schedule.crossings rank p ps)
end Presentation
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Presentation.schedule
