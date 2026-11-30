import Paper7.NativeBarrierHardPinGraph
namespace Paper7.NativeHardPins.Sparse
open DefinitionalCNF
open scoped BigOperators Classical
variable {V:Type} [Fintype V] {F:CNF V}
variable {R:Type} [CommRing R]

def label (P:Ports F) : Edge P→V := Sigma.fst

omit [Fintype V] in
theorem fiber_constant (P:Ports F) (v:V) (x:Edge P→Bool) (b:Bool):
    (∀e:PortPolynomial.Port (label P) v,x e.val=b) ↔ ∀i:Comb.Edge (P.degree v),x ⟨v,i⟩=b:=by
  constructor
  · intro h i;exact h ⟨⟨v,i⟩,rfl⟩
  · rintro h ⟨⟨u,i⟩,eq⟩;change u=v at eq;subst u;exact h i

def unused (P:Ports F):ℕ:=(Finset.univ.filter fun v=>P.degree v=0).card

theorem branch (d:ℕ) (s:Comb.Edge d→Bool):
    (∑b:Bool,if ∀i,s i=b then (1:R) else 0)=
      (if d=0 then 2 else 1)*(∏q:Fin (Comb.nodes d),if Comb.EqualAt d q s then 1 else 0):=by
  classical
  simp only [Fintype.prod_boole,Comb.equal_iff]
  by_cases dz:d=0
  · subst d;simp [Comb.Common]
  · rw [if_neg dz,one_mul];by_cases eq:Comb.Common s
    · obtain ⟨b,h⟩:=eq
      rw [if_pos (show Comb.Common s from ⟨b,h⟩),Finset.sum_eq_single b]
      · rw [if_pos h]
      · intro a _ ne;apply if_neg;intro all
        let i:Comb.Edge d:=.inl ⟨0,Nat.pos_of_ne_zero dz⟩
        exact ne ((all i).symm.trans (h i))
      · simp
    · rw [if_neg eq];exact Finset.sum_eq_zero (fun b _=>if_neg (fun h=>eq ⟨b,h⟩))

theorem copies (P:Ports F) (x:Edge P→Bool):
    (∏v,WireCopies.table (label P) (R:=R) (fun _ _=>1) v (fun e=>x e.val))=
      2^(unused P)*(∏u:Copies P,tensor P (.inl u) (fun e=>x e.val.1)):=by
  classical
  have at_ (v:V):WireCopies.table (label P) (R:=R) (fun _ _=>1) v (fun e=>x e.val)=
      (if P.degree v=0 then 2 else 1)*(∏q:Fin (Comb.nodes (P.degree v)),tensor P (.inl ⟨v,q⟩) (fun e=>x e.val.1)):=by
    unfold WireCopies.table
    simp only [fiber_constant,tensor,variable_value]
    exact branch (P.degree v) (fun i=>x ⟨v,i⟩)
  simp_rw [at_];rw [Finset.prod_mul_distrib,Fintype.prod_sigma]
  congr 1;rw [←Finset.prod_filter];simp [unused]

noncomputable def clauseWeight (P:Ports F) (x:Edge P→Bool):R:=
  ∏c:Fin F.length,tensor P (.inr c) (fun e=>x e.val.1)
noncomputable def graph (P:Ports F):NativeNetwork.Net R:=SourceHost.subdivide (endpoint P) (tensor P)

omit [Fintype V] in
theorem copied_clauses (P:Ports F) (z:V→Bool):clauseWeight (R:=R) P (z∘label P)=(if Holds F z then 1 else 0):=by
  unfold clauseWeight
  exact CNFPortNetwork.clause_product F z

theorem weighted (P:Ports F):2^unused P*NativeNetwork.contraction (graph (R:=R) P)=
    (Fintype.card {z:V→Bool // Holds F z}:R):=by
  classical
  letI : DecidableEq (Edge P):=fun _ _=>Classical.propDecidable _
  unfold graph;rw [SourceHost.subdivision,SourceHost.original,Finset.mul_sum]
  have step_: (∑x:Edge P→Bool, (2:R)^unused P*∏v:Vertex P,tensor P v (fun e=>x e.val.1))=
      ∑x:Edge P→Bool,(∏v,WireCopies.table (label P) (fun _ _=>1) v (fun e=>x e.val))*clauseWeight P x:=by
    apply Finset.sum_congr rfl;intro x _
    change (2:R)^unused P*(∏v:Copies P ⊕ Fin F.length,tensor P v (fun e=>x e.val.1))=_
    rw [Fintype.prod_sum_type,←mul_assoc,←copies];rfl
  refine step_.trans ?_
  rw [WireCopies.contraction]
  simp only [Finset.prod_const_one,one_mul]
  change (∑z:V→Bool,clauseWeight P (z∘label P))=_
  simp_rw [copied_clauses];rw [←Finset.sum_filter];simp [Fintype.card_subtype]

end Paper7.NativeHardPins.Sparse
#print axioms Paper7.NativeHardPins.Sparse.weighted

