import Paper7.DegreeThreeRegularDegree
import Paper7.DegreeThreePlaneDegree

noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Regular
open scoped Classical
namespace SplitArc
open PlaneCross.Diamond
variable {V E:Type} (G:Graph V E) (a:E)
theorem out (e:E):∃f:Edges a,(graph G a).src f=.inl (G.src e) ∧ decode a f=e:=by
  by_cases h:e=a
  · subst e;exact ⟨.inr 0,rfl,rfl⟩
  exact ⟨.inl ⟨e,h⟩,rfl,rfl⟩
theorem into (e:E):∃f:Edges a,(graph G a).dst f=.inl (G.dst e) ∧ decode a f=e:=by
  by_cases h:e=a
  · subst e;exact ⟨.inr 3,rfl,rfl⟩
  exact ⟨.inl ⟨e,h⟩,rfl,rfl⟩
theorem old (v:V) (loop:G.Loopless):(graph G a).Degree (.inl v)=G.Degree v:=by
  let emb:=incidentMap G a loop v
  apply Nat.card_congr (Equiv.ofBijective emb ⟨emb.injective,?_⟩)
  rintro ⟨e,he|he⟩
  · obtain ⟨f,src,back⟩:=out G a e
    exact ⟨⟨f,Or.inl (src.trans (congrArg Sum.inl he))⟩,Subtype.ext back⟩
  · obtain ⟨f,dst,back⟩:=into G a e
    exact ⟨⟨f,Or.inr (dst.trans (congrArg Sum.inl he))⟩,Subtype.ext back⟩
theorem old_through (v:V) (both:Through G v):Through (graph G a) (.inl v):=by
  obtain ⟨⟨e,he⟩,⟨f,hf⟩⟩:=both
  obtain ⟨one,first,_⟩:=out G a e
  obtain ⟨two,second,_⟩:=into G a f
  exact ⟨⟨one,first.trans (congrArg Sum.inl he)⟩,⟨two,second.trans (congrArg Sum.inl hf)⟩⟩
theorem fresh (i:Fin 2):(graph G a).Degree (.inr i)=3:=by
  have inj:∀i:Fin 2,Function.Injective (adjacent i):=by decide
  apply counted _ _ 3 (fun j=>.inr (adjacent i j)) (fun x y h=>inj i (Sum.inr.inj h))
  · intro j;fin_cases i <;>fin_cases j <;>first|(left;rfl)|(right;rfl)
  · exact cover G a i
theorem fresh_through (i:Fin 2):Through (graph G a) (.inr i):=by
  let o:Fin 2→Fin 4:=![1,3];let d:Fin 2→Fin 4:=![0,1]
  refine ⟨⟨.inr (o i),?_⟩,⟨.inr (d i),?_⟩⟩ <;>fin_cases i <;>rfl
end SplitArc
end Paper7.DegreeThreeHamiltonian.Regular
#print axioms Paper7.DegreeThreeHamiltonian.Regular.SplitArc.old
#print axioms Paper7.DegreeThreeHamiltonian.Regular.SplitArc.fresh
