import Paper7.DegreeThreeRegularDegree

noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Regular
open scoped Classical
namespace Xor
open XorGraph
variable {V E:Type} (G:Graph V E) (a b:E)
theorem out (e:E):∃f:Edges a b,(graph G a b).src f=.inl (G.src e) ∧ oldDecode a b f=e:=by
  by_cases x:e=a
  · subst e;exact ⟨.inr 0,rfl,by simp [oldDecode]⟩
  by_cases y:e=b
  · subst e;exact ⟨.inr 2,rfl,by simp [oldDecode]⟩
  exact ⟨.inl ⟨e,x,y⟩,rfl,rfl⟩
theorem into (e:E):∃f:Edges a b,(graph G a b).dst f=.inl (G.dst e) ∧ oldDecode a b f=e:=by
  by_cases x:e=a
  · subst e;exact ⟨.inr 1,rfl,by simp [oldDecode]⟩
  by_cases y:e=b
  · subst e;exact ⟨.inr 3,rfl,by simp [oldDecode]⟩
  exact ⟨.inl ⟨e,x,y⟩,rfl,rfl⟩
theorem old (v:V) (loop:G.Loopless) (ne:a≠b):(graph G a b).Degree (.inl v)=G.Degree v:=by
  let emb:=oldEmbedding G a b loop ne v
  apply Nat.card_congr (Equiv.ofBijective emb ⟨emb.injective,?_⟩)
  rintro ⟨e,he|he⟩
  · obtain ⟨f,src,back⟩:=out G a b e
    exact ⟨⟨f,Or.inl (src.trans (congrArg Sum.inl he))⟩,Subtype.ext back⟩
  · obtain ⟨f,dst,back⟩:=into G a b e
    exact ⟨⟨f,Or.inr (dst.trans (congrArg Sum.inl he))⟩,Subtype.ext back⟩
theorem old_through (v:V) (both:Through G v):Through (graph G a b) (.inl v):=by
  obtain ⟨⟨e,he⟩,⟨f,hf⟩⟩:=both
  obtain ⟨one,first,_⟩:=out G a b e
  obtain ⟨two,second,_⟩:=into G a b f
  exact ⟨⟨one,first.trans (congrArg Sum.inl he)⟩,⟨two,second.trans (congrArg Sum.inl hf)⟩⟩
theorem fresh (i:Fin 8):(graph G a b).Degree (.inr i)=3:=by
  have inj:∀i:Fin 8,Function.Injective (newIncident i):=by decide
  apply counted _ _ 3 (fun j=>.inr (newIncident i j)) (fun x y h=>inj i (Sum.inr.inj h))
  · intro j;fin_cases i <;>fin_cases j <;>first|(left;rfl)|(right;rfl)
  · exact new_cover G a b i
theorem fresh_through (i:Fin 8):Through (graph G a b) (.inr i):=by
  let o:Fin 8→Fin 14:=![4,3,6,8,9,10,1,13];let d:Fin 8→Fin 14:=![0,4,8,5,7,9,13,2]
  refine ⟨⟨.inr (o i),?_⟩,⟨.inr (d i),?_⟩⟩ <;>fin_cases i <;>rfl
end Xor
end Paper7.DegreeThreeHamiltonian.Regular
#print axioms Paper7.DegreeThreeHamiltonian.Regular.Xor.old
#print axioms Paper7.DegreeThreeHamiltonian.Regular.Xor.fresh
