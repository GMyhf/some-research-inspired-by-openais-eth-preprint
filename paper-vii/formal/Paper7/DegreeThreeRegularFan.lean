import Paper7.DegreeThreeRegularDegree
import Paper7.DegreeThreeArcDegree

/-! Attach one exterior vertex to the three distinguished ring
vertices. Only the middle connector points toward the new vertex. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Regular.Fan
open scoped Classical
variable {V E:Type} (G:Graph V E) (c:Fin 3→V)
def graph:Graph (V⊕Fin 1) (E⊕Fin 3) where
  src:=Sum.elim (Sum.inl ∘ G.src) (fun j=>if j=1 then Sum.inl (c j) else Sum.inr 0)
  dst:=Sum.elim (Sum.inl ∘ G.dst) (fun j=>if j=1 then Sum.inr 0 else Sum.inl (c j))
theorem old_old (u v:V):(graph G c).adjacent (.inl u) (.inl v)↔G.adjacent u v:=by
  constructor
  · rintro ⟨e|j,h,k⟩
    · exact ⟨e,Sum.inl.inj h,Sum.inl.inj k⟩
    · fin_cases j;cases h;cases k;cases h
  · rintro ⟨e,s,t⟩;exact ⟨.inl e,congrArg Sum.inl s,congrArg Sum.inl t⟩
theorem old_apex (v:V):(graph G c).adjacent (.inl v) (.inr 0)↔v=c 1:=by
  constructor
  · rintro ⟨e|j,h,k⟩
    · cases k
    · fin_cases j
      · cases h
      · exact (Sum.inl.inj h).symm
      · cases h
  · rintro rfl;exact ⟨.inr 1,rfl,rfl⟩
theorem apex_old (v:V):(graph G c).adjacent (.inr 0) (.inl v)↔v=c 0 ∨ v=c 2:=by
  constructor
  · rintro ⟨e|j,h,k⟩
    · cases h
    · fin_cases j
      · exact .inl (Sum.inl.inj k).symm
      · cases h
      · exact .inr (Sum.inl.inj k).symm
  · rintro (rfl|rfl)
    · exact ⟨.inr 0,rfl,rfl⟩
    · exact ⟨.inr 2,rfl,rfl⟩
theorem loopless (old:G.Loopless):(graph G c).Loopless:=by
  rintro (e|j) h
  · exact old e (Sum.inl.inj h)
  · fin_cases j <;>cases h
theorem foot_iff (v:V) (j:Fin 3):(graph G c).src (.inr j)=.inl v ∨ (graph G c).dst (.inr j)=.inl v↔c j=v:=by
  fin_cases j <;>simp [graph]
def incidents (v:V):(graph G c).Incident (.inl v)≃(G.Incident v⊕{j:Fin 3//c j=v}) where
  toFun e:=match e with
    | ⟨.inl b,h⟩=>.inl ⟨b,h.elim (fun h=>Or.inl (Sum.inl.inj h)) (fun h=>Or.inr (Sum.inl.inj h))⟩
    | ⟨.inr j,h⟩=>.inr ⟨j,(foot_iff G c v j).mp h⟩
  invFun
    | .inl e=>⟨.inl e.val,e.property.elim (fun h=>Or.inl (congrArg Sum.inl h)) (fun h=>Or.inr (congrArg Sum.inl h))⟩
    | .inr j=>⟨.inr j.val,(foot_iff G c v j.val).mpr j.property⟩
  left_inv:=by rintro ⟨e|j,h⟩ <;>rfl
  right_inv:=by rintro (e|j) <;>rfl
theorem degree_old [Finite E] (v:V):(graph G c).Degree (.inl v)=G.Degree v+Nat.card {i:Fin 3//c i=v}:=by
  rw [Graph.Degree,Nat.card_congr (incidents G c v),Nat.card_sum];rfl
theorem multiple (inj:Function.Injective c) (v:V):Nat.card {i:Fin 3//c i=v}=if ∃i,c i=v then 1 else 0:=by
  by_cases has:∃i,c i=v
  · rw [if_pos has,Nat.card_eq_one_iff_unique];obtain ⟨i,h⟩:=has
    exact ⟨⟨fun x y=>Subtype.ext (inj (x.property.trans y.property.symm))⟩,⟨⟨i,h⟩⟩⟩
  · haveI :IsEmpty {i:Fin 3//c i=v}:=⟨fun x=>has ⟨x.val,x.property⟩⟩
    simp [has]
theorem degree_apex:(graph G c).Degree (.inr 0)=3:=by
  apply counted _ _ 3 (fun j=>.inr j) Sum.inr_injective
  · intro j;fin_cases j <;>first|(left;rfl)|(right;rfl)
  · rintro (e|i) h
    · rcases h with h|h <;>cases h
    · exact ⟨i,rfl⟩
theorem through (old:∀v,Through G v):∀v,Through (graph G c) v:=by
  rintro (v|i)
  · obtain ⟨⟨e,h⟩,⟨f,k⟩⟩:=old v
    exact ⟨⟨.inl e,congrArg Sum.inl h⟩,⟨.inl f,congrArg Sum.inl k⟩⟩
  · have eq:i=0:=Subsingleton.elim _ _;subst i;exact ⟨⟨.inr 0,rfl⟩,⟨.inr 1,rfl⟩⟩
end Paper7.DegreeThreeHamiltonian.Regular.Fan
#print axioms Paper7.DegreeThreeHamiltonian.Regular.Fan.degree_old
#print axioms Paper7.DegreeThreeHamiltonian.Regular.Fan.degree_apex
