import Paper7.MarkedEqualityComb
import Paper7.NativeBarrierHardPinContraction

/-! Attach a literal pair to precisely the root equality tensor of each
occurring variable in the source's trivalent comb. All newly subdividing
equalities are unweighted. Unused declarations supply their two-term sum. -/

namespace Paper7.NativeHardPins.Marked
open Sparse DefinitionalCNF
open scoped BigOperators Classical
variable {V R : Type} [Fintype V] [CommRing R] {F : CNF V}

noncomputable def table (P : Ports F) (U : V→Bool→R) :
    (v : Vertex P) → (Port P v→Bool) → R
  | .inl ⟨v,q⟩,s =>
      (if q.val=0 then U v (s (localPort P v q (.inl (Comb.anchor (P.degree v) q))
        (Comb.anchor_at (P.degree v) q))) else 1)*tensor P (.inl ⟨v,q⟩) s
  | .inr c,s => tensor P (.inr c) s

omit [Fintype V] in
theorem copy_value (P : Ports F) (U : V→Bool→R) (v : V)
    (q : Fin (Comb.nodes (P.degree v))) (x : Edge P→Bool) :
    table P U (.inl ⟨v,q⟩) (fun e=>x e.val.1)=
      Comb.weighted (P.degree v) (U v) q (fun i=>x ⟨v,i⟩) := by
  classical
  simp only [table,tensor,variable_value,Comb.weighted,local_edge]

noncomputable def unused (P : Ports F) (U : V→Bool→R) : R :=
  ∏v,if P.degree v=0 then U v false+U v true else 1

theorem copies (P : Ports F) (U : V→Bool→R) (x : Edge P→Bool) :
    (∏v,WireCopies.table (label P) U v (fun e=>x e.val))=
      unused P U*(∏v:Copies P,table P U (.inl v) (fun e=>x e.val.1)) := by
  classical
  have each (v : V) : WireCopies.table (label P) U v (fun e=>x e.val)=
      (if P.degree v=0 then U v false+U v true else 1)*
        ∏q:Fin (Comb.nodes (P.degree v)),table P U (.inl ⟨v,q⟩) (fun e=>x e.val.1) := by
    unfold WireCopies.table
    simp only [fiber_constant,copy_value]
    exact Comb.weighted_branch (P.degree v) (U v) (fun i=>x ⟨v,i⟩)
  simp_rw [each]
  rw [Finset.prod_mul_distrib,Fintype.prod_sigma]
  rfl

noncomputable def network (P : Ports F) (U : V→Bool→R) : NativeNetwork.Net R :=
  SourceHost.subdivide (endpoint P) (table P U)

theorem original (P : Ports F) (U : V→Bool→R) :
    unused P U*NativeNetwork.contraction (network P U)=
      ∑z:V→Bool,(∏v,U v (z v))*(if Holds F z then 1 else 0) := by
  classical
  letI : DecidableEq (Edge P) := fun _ _=>Classical.propDecidable _
  unfold network
  rw [SourceHost.subdivision,SourceHost.original,Finset.mul_sum]
  have step : (∑x:Edge P→Bool,unused P U*∏v:Vertex P,table P U v (fun e=>x e.val.1))=
      ∑x:Edge P→Bool,(∏v,WireCopies.table (label P) U v (fun e=>x e.val))*clauseWeight P x := by
    apply Finset.sum_congr rfl
    intro x _
    change unused P U*(∏v:Copies P ⊕ Fin F.length,table P U v (fun e=>x e.val.1))=_
    rw [Fintype.prod_sum_type,←mul_assoc,←copies]
    rfl
  refine step.trans ?_
  rw [WireCopies.contraction]
  change (∑z:V→Bool,(∏v,U v (z v))*clauseWeight P (z∘label P))=_
  simp only [copied_clauses]

theorem models (P : Ports F) (U : V→Bool→R) :
    unused P U*NativeNetwork.contraction (network P U)=
      ∑z:{z:V→Bool // Holds F z},∏v,U v (z.val v) := by
  classical
  rw [original]
  simp only [mul_ite,mul_one,mul_zero]
  rw [←Finset.sum_filter]
  exact Finset.sum_subtype _ (fun _=>by simp) _

end Paper7.NativeHardPins.Marked
#print axioms Paper7.NativeHardPins.Marked.original
#print axioms Paper7.NativeHardPins.Marked.models
