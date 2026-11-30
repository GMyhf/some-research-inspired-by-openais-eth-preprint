import Paper7.HamiltonianFlowRoot

/-! The unconditioned partition function of this single literal-weight
graph is the original arithmetic circuit output. Its size depends only
on the source program length and the semantic degree of its final gate. -/
noncomputable section
namespace Paper7.HamiltonianLedger
open HamiltonianFlow HamiltonianResidual HamiltonianNetwork TreeDescent MvPolynomial SharedCircuit
open scoped BigOperators Classical
variable {I K:Type} [Field K] {n:ℕ}

abbrev Nodes (p:Program (ArithGate I K) n) (k:ℕ):=Boundary n⊕(network (k+1) p).H

def closed (p:Program (ArithGate I K) n) (i:Fin n) (k:ℕ):Rows (Nodes p k) (Alphabet (k+1)) I K 5:=
  ((pins i k (p.run gate i).base).reindex Sum.inl).union (network (k+1) p).rows

theorem closed_size (p:Program (ArithGate I K) n) (i:Fin n) (k:ℕ):
    Fintype.card (Nodes p k)≤n+1+(n+3)^2 ∧ Fintype.card (closed p i k).F≤n+2+(n+2)*(n+(k+1)+3):=by
  obtain ⟨a,b⟩:=size p (k+1)
  simp only [Nodes,Boundary,closed,Rows.union,Rows.reindex,pins,RootFacet,Fintype.card_sum,
    Fintype.card_option,Fintype.card_fin,Fintype.card_unit]
  constructor <;>omega

theorem sealed (p:Program (ArithGate I K) n) (i:Fin n) (k:ℕ):
    (∑x:Nodes p k→Alphabet (k+1),(closed p i k).value x)=
      ∑x:State n (k+1),(pins (I:=I) i k (p.run gate i).base).value x*(network (k+1) p).value x:=by
  let f:=fun x:Nodes p k→Alphabet (k+1)=>(closed p i k).value x
  have s:=split_sum (S:=Boundary n) (T:=(network (k+1) p).H) f
  refine (allSum (fun _=>rfl)).trans (s.trans (allSum (fun x=>?_)))
  unfold Open.value;rw [Finset.mul_sum];apply allSum;intro h
  unfold f closed;rw [Rows.united,Rows.reindexed];rfl

theorem polynomial (p:Program (ArithGate I K) n) (i:Fin n) (k:ℕ) (degree:(p.formal.values X i).totalDegree≤k+1):
    (∑x:Nodes p k→Alphabet (k+1),(closed p i k).value x)=p.formal.values X i:=by
  rw [sealed]
  simp_rw [pinned]
  let base:K:=(p.run gate i).base
  let F:=fun x:State n (k+1)=>(network (k+1) p).value x
  have both (x:State n (k+1)):
      (if x=cold n k then C base else if x=hot i k then 1 else 0)*F x=
      (if x=cold n k then C base*F x else 0)+(if x=hot i k then F x else 0):=by
    by_cases h:x=cold n k
    · have no:x≠hot i k:=fun eq=>distinct i k (h.symm.trans eq)
      rw [if_pos h,if_pos h,if_neg no,add_zero]
    · rw [if_neg h,if_neg h,zero_add];by_cases j:x=hot i k
      · rw [if_pos j,if_pos j,one_mul]
      · rw [if_neg j,if_neg j,zero_mul]
  change (∑x:State n (k+1),(if x=cold n k then C base else if x=hot i k then 1 else 0)*F x)=_
  simp_rw [both];rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,F]
  rw [correct p _ (by rw [low_cold];omega),cold_value,mul_one,correct p _ (low_hot i k).le,hot_value]
  have sem:=source_split p i (k+1) degree
  simpa only [Nat.zero_lt_succ,if_true,Nat.add_sub_cancel] using sem.symm

end Paper7.HamiltonianLedger
#print axioms Paper7.HamiltonianLedger.closed_size
#print axioms Paper7.HamiltonianLedger.polynomial
