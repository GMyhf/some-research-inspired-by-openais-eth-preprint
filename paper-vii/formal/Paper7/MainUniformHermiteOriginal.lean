import Paper7.MainUniformHermiteTopology

/-! The fixed ordinary generator produces the indexed aggregation layer
from the bare dimensions. Its output recovers the origin value over
each commutative rational algebra and the source value of a prepared
sparsification leaf from its prescribed node outputs. -/
noncomputable section
namespace Paper7.MainUniform.Hermite.Layer
open NativeDfsControl NativeDfsControl.Files NativeBinary
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Polynomial
open scoped BigOperators Polynomial

def Grid.inputs {A:Type} (g:Grid) (X:Fin g.Q→Fin g.J→A) (r:ℕ):A:=X (g.query r).i (g.query r).j

theorem query_pair (g:Grid) (i:Fin g.Q) (j:Fin g.J):
    g.query (j.val+g.J*i.val)=⟨g.Q,g.J,i,j⟩:=by
  have hi:(j.val+g.J*i.val)/g.J%g.Q=i.val:=by
    rw [Nat.add_mul_div_left _ _ g.orders,Nat.div_eq_of_lt j.isLt,Nat.zero_add,Nat.mod_eq_of_lt i.isLt]
  have hj:(j.val+g.J*i.val)%g.J=j.val:=by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]
  simp only [Grid.query,hi,hj]

theorem sum_value {A:Type} [CommRing A] [Algebra ℚ A] (g:Grid) (X:Fin g.Q→Fin g.J→A) (m:ℕ→A):
    Dag.run g.W (g.inputs X) 0 (rows g g.size) m (2*g.size)=
      ∑i,∑j,algebraMap ℚ A (MainHermite.weight (MainSparse.point g.Q) (MainSparse.point_inj g.Q) g.J i j)*X i j:=by
  let f:=fun r=>g.inputs X r*algebraMap ℚ A (coefficient (g.query r))
  calc
    _ = ∑r∈Finset.range g.size,f r:=executed g _ m _ le_rfl
    _ = ∑r:Fin (g.Q*g.J),f r.val:=(Fin.sum_univ_eq_sum_range f g.size).symm
    _ = ∑z:Fin g.Q×Fin g.J,f (finProdFinEquiv z).val:=(finProdFinEquiv.sum_comp (fun r=>f r.val)).symm
    _ = _:=by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl;intro i _
      apply Finset.sum_congr rfl;intro j _
      let r:=j.val+g.J*i.val
      have pair_:=query_pair g i j
      have pi_:(g.query r).i=i:=Fin.ext (congrArg (fun q:Query=>q.i.val) pair_)
      have pj_:(g.query r).j=j:=Fin.ext (congrArg (fun q:Query=>q.j.val) pair_)
      have cf:coefficient (g.query r)=coefficient ⟨g.Q,g.J,i,j⟩:=congrArg coefficient pair_
      change X (g.query r).i (g.query r).j*algebraMap ℚ A (coefficient (g.query r))=_
      rw [pi_,pj_,cf,mul_comm]
      rfl

theorem polynomial_value {A:Type} [CommRing A] [Algebra ℚ A] (g:Grid) (f:A[X]) (m:ℕ→A)
    (degree_:f.degree<(g.size:ℕ)):
    let values:=fun (i:Fin g.Q) (j:Fin g.J)=>(taylor (algebraMap ℚ A (MainSparse.point g.Q i)) f).coeff j.val
    Dag.run g.W (g.inputs values) 0 (rows g g.size) m (2*g.size)=f.eval 0:=by
  dsimp only;rw [sum_value]
  exact (MainHermite.algebra_origin (MainSparse.point g.Q) (MainSparse.point_inj g.Q) g.J f
    (by simpa only [Fintype.card_fin] using degree_)).symm

theorem original:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀g:Grid,
    let P:=A*(g.source.length+1)^e
    ∃t≤P,FileCall.Returns D o (Fields.word g.source) (Fields.word g.output) t P ∧
      Dag.readRows g.B g.W (2*g.size+1) (wire g.B (rows g g.size))=some (rows g g.size,[]) ∧
      Dag.Checked g.B g.W g.size 0 (rows g g.size) ∧
      ∀(S:Type) [CommRing S] [Algebra ℚ S] (f:S[X]) (m:ℕ→S),f.degree<(g.size:ℕ)→
        Dag.run g.W (g.inputs fun i j=>(taylor (algebraMap ℚ S (MainSparse.point g.Q i)) f).coeff j.val)
          0 (rows g g.size) m (2*g.size)=f.eval 0:=by
  obtain ⟨D,o,A,e,correct⟩:=compiled
  refine ⟨D,o,A,e,fun g=>?_⟩
  obtain ⟨t,ht,done_⟩:=correct g
  exact ⟨t,ht,done_,parsed_rows g,checked g _ le_rfl,fun _ _ _ f m h=>polynomial_value g f m h⟩

end Paper7.MainUniform.Hermite.Layer
#print axioms Paper7.MainUniform.Hermite.Layer.sum_value
#print axioms Paper7.MainUniform.Hermite.Layer.original
