import Paper7.DegreeThreeRegularTour

/-! Carry the old forced arc's factor to the first half of its
subdivision. Every other new arc has weight one. This is an
identity in any commutative semiring, in particular over a
polynomial ring of edge weights. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Regular.Fan
open Equiv Equiv.Perm
open scoped Classical BigOperators
instance enumeration {A B:Type} [Fintype A] (H:Graph A B):Fintype H.Supported:=by
  unfold Graph.Supported;exact Fintype.ofFinite _
variable {V E R:Type} [Fintype V] [DecidableEq V] [CommSemiring R] {G:Graph V E}
variable (K:Chain G) (weight:V→V→R)
def lifted:(V⊕Fin 1)→(V⊕Fin 1)→R
  | .inl u,.inl v=>weight u v
  | .inl _,.inr _=>weight (K.c 1) (K.c 2)
  | .inr _,_=>1
theorem one_tour (p:G.Supported):
    (∏v,lifted K weight v ((extend K p).val v))=∏v,weight v (p.val v):=by
  have each (u:V):lifted K weight (.inl u) ((extend K p).val (.inl u))=weight u (p.val u):=by
    change lifted K weight (.inl u) (CycleSplice.added (k:=0) p.val (K.c 1) (.inl u))=_
    rw [CycleSplice.old];split_ifs with at_
    · subst u;change weight _ (K.c 2)=_;rw [K.unique1 _ (p.property.2 _)]
    · rfl
  have old_:(∏u:V,lifted K weight (.inl u) ((extend K p).val (.inl u)))=∏v,weight v (p.val v):=
    Finset.prod_congr rfl (fun u _=>each u)
  have fresh_:(∏i:Fin 1,lifted K weight (.inr i) ((extend K p).val (.inr i)))=1:=by
    simp only [lifted,Finset.prod_const_one]
  rw [Fintype.prod_sum_type,old_,fresh_,mul_one]
theorem weighted_hamiltonian:
    (∑q:(graph G K.c).Supported,∏v,lifted K weight v (q.val v))=
      ∑p:G.Supported,∏v,weight v (p.val v):=by
  let item:=fun q:(graph G K.c).Supported=>∏v,lifted K weight v (q.val v)
  calc _=∑p:G.Supported,item (cycles K p):=((cycles K).sum_comp item).symm
       _=∑p:G.Supported,∏v,weight v (p.val v):=Finset.sum_congr rfl (fun p _=>one_tour K weight p)
omit [Fintype V] [DecidableEq V] in
theorem unit_arcs (h:weight (K.c 1) (K.c 2)=1):
    lifted K weight (.inl (K.c 1)) (.inl (K.c 2))=1 ∧ lifted K weight (.inl (K.c 1)) (.inr 0)=1 ∧
      lifted K weight (.inr 0) (.inl (K.c 2))=1 ∧ lifted K weight (.inr 0) (.inl (K.c 0))=1:=
  ⟨h,h,rfl,rfl⟩
end Paper7.DegreeThreeHamiltonian.Regular.Fan
#print axioms Paper7.DegreeThreeHamiltonian.Regular.Fan.weighted_hamiltonian
#print axioms Paper7.DegreeThreeHamiltonian.Regular.Fan.unit_arcs
