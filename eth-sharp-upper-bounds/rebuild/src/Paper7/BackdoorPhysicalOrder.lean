import Paper7.BackdoorPhysicalOccurrence

namespace Paper7.QuadraticVerifier.BackdoorCount.Explicit
def before (a b:Triple n):Prop:=
  a.first_<b.first_ ∨ a.first_=b.first_ ∧ (a.second<b.second ∨ a.second=b.second ∧ a.third<b.third)

theorem directions (a b:Triple n):before a b ∨ a=b ∨ before b a:=by
  rcases a with ⟨i,j,k⟩;rcases b with ⟨u,v,w⟩
  simp only [before,Triple.mk.injEq]
  rcases lt_trichotomy i u with h|rfl|h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy j v with h|rfl|h
    · exact Or.inl (Or.inr ⟨rfl,Or.inl h⟩)
    · rcases lt_trichotomy k w with h|rfl|h
      · exact Or.inl (Or.inr ⟨rfl,Or.inr ⟨rfl,h⟩⟩)
      · exact Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl,Or.inr ⟨rfl,h⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,Or.inl h⟩))
  · exact Or.inr (Or.inr (Or.inl h))

theorem before_asymm {a b:Triple n} (h:before a b):¬before b a:=by
  simp only [before,Fin.lt_def,Fin.ext_iff] at *;omega

theorem sorted (n:ℕ):(roster n).Pairwise before:=by
  rw [roster,List.pairwise_flatMap]
  constructor
  · intro i _;rw [List.pairwise_flatMap];constructor
    · intro j _;apply List.pairwise_map.mpr
      exact (List.pairwise_lt_finRange n).imp (fun h=>Or.inr ⟨rfl,Or.inr ⟨rfl,h⟩⟩)
    · apply (List.pairwise_lt_finRange n).imp;intro x y xy p hp q hq
      obtain ⟨a,_,rfl⟩:=List.mem_map.mp hp;obtain ⟨b,_,rfl⟩:=List.mem_map.mp hq
      exact Or.inr ⟨rfl,Or.inl xy⟩
  · apply (List.pairwise_lt_finRange n).imp;intro x y xy p hp q hq
    obtain ⟨j,_,hp⟩:=List.mem_flatMap.mp hp;obtain ⟨a,_,rfl⟩:=List.mem_map.mp hp
    obtain ⟨l,_,hq⟩:=List.mem_flatMap.mp hq;obtain ⟨b,_,rfl⟩:=List.mem_map.mp hq
    exact Or.inl xy

theorem least_of_found (L:Input n r) (B:Support n) (t:Triple n) (found:firstOpen L B=some t):
    active L B t=true ∧ ∀u,before u t→active L B u=false:=by
  obtain ⟨ok,as,bs,split_,none_⟩:=List.find?_eq_some_iff_append.mp found
  have ord:=sorted n;rw [split_,List.pairwise_append] at ord
  refine ⟨ok,?_⟩;intro u prev
  have belongs:=member u;rw [split_,List.mem_append,List.mem_cons] at belongs
  rcases belongs with h|rfl|h
  · simpa using none_ u h
  · exact False.elim (before_asymm prev prev)
  · exact False.elim (before_asymm prev ((List.pairwise_cons.mp ord.2.1).1 u h))

theorem found_iff (L:Input n r) (B:Support n) (t:Triple n):
    firstOpen L B=some t ↔ active L B t=true ∧ ¬∃u,before u t ∧ active L B u=true:=by
  constructor
  · intro h;obtain ⟨on_,small⟩:=least_of_found L B t h
    exact ⟨on_,fun ⟨u,prev,yes⟩=>Bool.false_ne_true ((small u prev).symm.trans yes)⟩
  · rintro ⟨on_,small⟩;cases found:firstOpen L B with
    | none=>exact False.elim ((List.find?_eq_none.mp found) t (member t) on_)
    | some u=>
      obtain ⟨live,first_⟩:=least_of_found L B u found
      rcases directions u t with prev|rfl|late
      · exact False.elim (small ⟨u,prev,live⟩)
      · rfl
      · exact False.elim (Bool.false_ne_true ((first_ t late).symm.trans on_))

end Paper7.QuadraticVerifier.BackdoorCount.Explicit
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.sorted
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.found_iff
