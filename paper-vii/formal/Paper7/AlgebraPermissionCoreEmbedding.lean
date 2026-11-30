import Paper7.AlgebraPermissionRepairVertices

/-! Place an arbitrary bounded-total-degree directed graph in a fixed
pure arena, avoiding all forbidden arcs. The protected entry and exit are
never used and the injection respects the actual supplied adjacency. -/
namespace Paper7.PermissionCoreEmbedding

open Finset PermissionSecretTour PermissionPureVertices PermissionRepairVertices
open scoped Classical BigOperators

variable {V X:Type} [DecidableEq V] [Fintype X] [DecidableEq X]
  (F:Finset (Arc V)) (J:Finset (Arc X)) (R:Finset V) (A D:V)

omit [Fintype X] [DecidableEq X] in
theorem loopless (G:Finset (Arc X)) (x:X) : ¬banned G x x := by
  rintro ⟨e,_,eq⟩
  exact e.property ((congrArg Prod.fst eq).trans (congrArg Prod.snd eq).symm)

theorem embed (d:ℕ) (start:A∈R) (degreeR:∀v∈R,degree F v≤d)
    (degreeJ:∀x,degree J x≤3) (room:Fintype.card X+2+4*d≤R.card) :
    ∃f:X↪V,(∀x,f x∈R ∧ f x≠A ∧ f x≠D ∧ ¬banned F A (f x)) ∧
      ∀x y,banned J x y → ¬banned F (f x) (f y) := by
  classical
  let good (T:Finset X) (f:X→V) := Set.InjOn f T ∧
    (∀x∈T,f x∈R ∧ f x≠A ∧ f x≠D ∧ ¬banned F A (f x)) ∧
    ∀x∈T,∀y∈T,banned J x y → ¬banned F (f x) (f y)
  have build (T:Finset X):∃f:X→V,good T f:=by
    induction T using Finset.induction_on with
    | empty=>exact ⟨fun _=>A,by simp [good]⟩
    | insert v T hv ih=>
      obtain ⟨f,inj,placed,arcs⟩:=ih
      let near:=T∩neighbours J v
      let holes:=near.biUnion (fun x=>neighbours F (f x))
      let used:Finset V:={A,D}∪(T.image f∪(neighbours F A∪holes))
      have small:holes.card≤3*d:=calc
        _ ≤ ∑x∈near,(neighbours F (f x)).card:=card_biUnion_le
        _ ≤ ∑_x∈near,d:=sum_le_sum (fun x h=>(neighbours_card F _).trans (degreeR _ (placed x (mem_inter.mp h).1).1))
        _ = near.card*d:=by simp
        _ ≤ 3*d:=Nat.mul_le_mul_right _ ((card_le_card (inter_subset_right (s₁:=T) (s₂:=neighbours J v))).trans ((neighbours_card J v).trans (degreeJ v)))
      have used_:used.card≤2+T.card+4*d:=by
        have a:({A,D}:Finset V).card≤2:=(card_insert_le ..).trans (by simp)
        have b: (T.image f).card≤T.card:=card_image_le
        have c: (neighbours F A).card≤d:=(neighbours_card F A).trans (degreeR A start)
        have h:=card_union_le ({A,D}:Finset V) (T.image f∪(neighbours F A∪holes))
        have h':=card_union_le (T.image f) (neighbours F A∪holes)
        have h'':=card_union_le (neighbours F A) holes
        dsimp only [used];omega
      have orig:=card_le_univ (insert v T)
      rw [card_insert_of_notMem hv] at orig
      obtain ⟨p,inR,free⟩:=exists_mem_notMem_of_card_lt_card (show used.card<R.card by omega)
      have loose:p∉({A,D}:Finset V) ∧ p∉T.image f ∧ p∉neighbours F A ∧ p∉holes:=by
        simpa only [used,mem_union,not_or] using free
      have adj (x:X) (hx:x∈T) (n:x∈neighbours J v) :
          ¬banned F (f x) p ∧ ¬banned F p (f x):=by
        have clear : p∉neighbours F (f x):=fun h=>loose.2.2.2 (mem_biUnion.mpr ⟨x,mem_inter.mpr ⟨hx,n⟩,h⟩)
        exact ⟨fun h=>clear (neighbours_cover _ _ _ (Or.inl h)),fun h=>clear (neighbours_cover _ _ _ (Or.inr h))⟩
      let g(x:X):=if x=v then p else f x
      refine ⟨g,?_,?_,?_⟩
      · intro x hx y hy eq
        by_cases xx:x=v <;> by_cases yy:y=v
        · exact xx.trans yy.symm
        · have eq':f y=p:=by simpa [g,xx,yy] using eq.symm
          exact (loose.2.1 (mem_image.mpr ⟨y,(mem_insert.mp hy).resolve_left yy,eq'⟩)).elim
        · have eq':f x=p:=by simpa [g,xx,yy] using eq
          exact (loose.2.1 (mem_image.mpr ⟨x,(mem_insert.mp hx).resolve_left xx,eq'⟩)).elim
        · exact inj ((mem_insert.mp hx).resolve_left xx) ((mem_insert.mp hy).resolve_left yy) (by simpa [g,xx,yy] using eq)
      · intro x hx
        by_cases xx:x=v
        · have n:p≠A ∧ p≠D:=by simpa using loose.1
          simpa [g,xx] using ⟨inR,n.1,n.2,fun h=>loose.2.2.1 (neighbours_cover F A p (Or.inl h))⟩
        · simpa [g,xx] using placed x ((mem_insert.mp hx).resolve_left xx)
      · intro x hx y hy h
        by_cases xx:x=v <;> by_cases yy:y=v
        · exact (loopless J v (by simpa [xx,yy] using h)).elim
        · have ny:y∈neighbours J v:=neighbours_cover _ _ _ (Or.inl (xx ▸ h))
          simpa [g,xx,yy] using (adj y ((mem_insert.mp hy).resolve_left yy) ny).2
        · have nx:x∈neighbours J v:=neighbours_cover _ _ _ (Or.inr (yy ▸ h))
          simpa [g,xx,yy] using (adj x ((mem_insert.mp hx).resolve_left xx) nx).1
        · simpa [g,xx,yy] using arcs x ((mem_insert.mp hx).resolve_left xx) y ((mem_insert.mp hy).resolve_left yy) h
  obtain ⟨f,inj,valid,arcs⟩:=build univ
  exact ⟨⟨f,fun x y eq=>inj (mem_univ x) (mem_univ y) eq⟩,fun x=>valid x (mem_univ _),
    fun x y=>arcs x (mem_univ _) y (mem_univ _)⟩

#print axioms embed
end Paper7.PermissionCoreEmbedding
