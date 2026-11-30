import Paper7.DNNFExplicitNativeVisits
import Paper7.AlgebraPermissionExposedFirstFitSeats

/-! Both endpoint identifiers refer to the original signed file order.
A variable row sees one pin and at most eight real edge occurrences,
including parallel clauses. A unit row sees one end and an edge two. -/
namespace Paper7.DNNF.Explicit.NativeLayout
open Finset
open scoped BigOperators
variable (N:ℕ) [NeZero N]

def wires (N:ℕ):=N*N+(Printed.entries N).length*2
def sites (N:ℕ):=N*N+(N*N+(Printed.entries N).length)
def wireId (N:ℕ):Wire N≃Fin (wires N):=
  ((Equiv.refl _).sumCongr (((Equiv.refl _).prodCongr finTwoEquiv.symm).trans finProdFinEquiv)).trans finSumFinEquiv
def siteId (N:ℕ):Site N≃Fin (sites N):=((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv
def indexed (p:Fin (wires N)×Bool):Fin (sites N):=siteId N (owner N ((wireId N).symm p.1,p.2))

theorem card_test {X:Type} [Fintype X] (P:X→Prop) [DecidablePred P]:
    Fintype.card {x:X // P x}=(∑x:X,if P x then 1 else 0:ℕ):=by
  rw [Fintype.card_subtype,Finset.card_filter]

theorem original_degree (v:Site N):Fintype.card {p:Wire N×Bool // owner N p=v}≤9:=by
  classical
  rw [card_test,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,owner,if_false,if_true,Bool.false_eq_true]
  rcases v with u|i|e
  · simp only [Sum.inr_ne_inl,if_false,Nat.zero_add,Sum.inl.injEq,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,
      variableAt,Sum.elim_inl,Sum.elim_inr,id_eq]
    have a:=port_weight N u false
    have h:=port_weight N u true
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq',mem_univ,if_true];omega
  · simp only [Sum.inr.injEq,Sum.inl_ne_inr,if_false,Nat.add_zero]
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type];simp [clauseAt]
  · simp only [Sum.inr.injEq,Sum.inl_ne_inr,if_false,Nat.add_zero]
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type];simp [clauseAt]

theorem degree (u:Fin (sites N)):Fintype.card {p:Fin (wires N)×Bool // indexed N p=u}≤9:=by
  let z:Site N:=(siteId N).symm u
  let eq: {p:Wire N×Bool // owner N p=z}≃{q:Fin (wires N)×Bool // indexed N q=u}:=
    ((wireId N).prodCongr (Equiv.refl _)).subtypeEquiv (p:=fun p=>owner N p=z) (q:=fun q=>indexed N q=u)
      (by intro p;change (owner N p=z)↔siteId N (owner N ((wireId N).symm (wireId N p.1),p.2))=u
          rw [Equiv.symm_apply_apply];exact (siteId N).eq_symm_apply)
  rw [←Fintype.card_congr eq];exact original_degree N z

end Paper7.DNNF.Explicit.NativeLayout
#print axioms Paper7.DNNF.Explicit.NativeLayout.degree
