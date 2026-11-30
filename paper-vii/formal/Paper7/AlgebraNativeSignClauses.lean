import Paper7.AlgebraNativePolynomialPrograms
import Paper7.AlgebraFixedClauseShape
import Paper7.AlgebraSourceCNFGraph

/-! The actual ordinary clause interface, on one fixed occurrence
skeleton. Every supplied sign is an explicit Boolean input; clause
entries use their usual product formula, without a private lookup. -/

namespace Paper7.NativeSigns

open NativeNetwork SourceHost SourceFormula DefinitionalCNF CNFCloning CNFPortNetwork
  PortPolynomial MvPolynomial Finset
open scoped BigOperators Classical

variable {V A : Type} [Fintype V] [CommRing A] (F : CNF V)

def raw (i : Position F) (s : FixedClause.Signs F) : ℤ := (s i).toNat

noncomputable def literal (i : Position F) (v : Bool) : MvPolynomial (Position F) A :=
  if v then X i else 1-X i

noncomputable def clause (c : Fin F.length) (x : Port (clauseEnd F) c→Bool) : MvPolynomial (Position F) A :=
  1-(∏j : Fin F[c].length,(1-literal F ⟨c,j⟩ (x ⟨⟨c,j⟩,rfl⟩)))

noncomputable def tables :
    (v : Nodes F)→({e : Position F×Bool // sideOwner F e=v}→Bool)→MvPolynomial (Position F) A
  | .inl v,x => WireCopies.table (owner F) (fun _ _=>1) v
      (fun p=>x ⟨(p.val,false),congrArg Sum.inl p.property⟩)
  | .inr c,x => clause F c (fun p=>x ⟨(p.val,true),congrArg Sum.inr p.property⟩)

noncomputable def net : Net (MvPolynomial (Position F) A) := subdivide (sideOwner F) (tables F)

def satisfied (s : FixedClause.Signs F) (c : Fin F.length) (x : Port (clauseEnd F) c→Bool) : Bool :=
  (List.ofFn (fun j : Fin F[c].length=>decide (x ⟨⟨c,j⟩,rfl⟩=s ⟨c,j⟩))).any id

omit [Fintype V] in
theorem literal_eval (s : FixedClause.Signs F) (i : Position F) (v : Bool) :
    eval (fun p=>(raw F p s : A)) (literal F i v)=if v=s i then 1 else 0 := by
  cases v <;> cases hs : s i <;> simp [literal,raw,hs]

private theorem or_product {n : ℕ} (b : Fin n→Bool) :
    (1: A)-(∏i : Fin n,(1-(if b i then 1 else 0)))=if (List.ofFn b).any id then 1 else 0 := by
  by_cases h : ∃i,b i=true
  · obtain ⟨i,hi⟩ := h
    have yes : (List.ofFn b).any id=true := List.any_eq_true.mpr ⟨b i,List.mem_ofFn.mpr ⟨i,rfl⟩,hi⟩
    have zero : (∏j : Fin n,((1:A)-(if b j then 1 else 0)))=0 :=
      Finset.prod_eq_zero (mem_univ i) (by simp [hi])
    simp [yes,zero]
  · have no (i : Fin n) : b i=false := Bool.eq_false_iff.mpr (fun hi=>h ⟨i,hi⟩)
    simp [no]

omit [Fintype V] in
theorem clause_eval (s : FixedClause.Signs F) (c : Fin F.length) (x : Port (clauseEnd F) c→Bool) :
    eval (fun p=>(raw F p s : A)) (clause F c x)=if satisfied F s c x then 1 else 0 := by
  simp only [clause,map_sub,map_one,map_prod,literal_eval]
  simpa only [satisfied,decide_eq_true_eq] using
    (or_product (A:=A) (fun j : Fin F[c].length=>decide (x ⟨⟨c,j⟩,rfl⟩=s ⟨c,j⟩)))

omit [Fintype V] in
theorem repaint_holds (s : FixedClause.Signs F) (z : V→Bool) :
    Holds (FixedClause.repaint F s) z ↔
      ∀c,satisfied F s c (fun p=>z (owner F p.val))=true := by
  simp only [Holds,FixedClause.repaint,List.forall_mem_ofFn_iff]
  apply forall_congr'
  intro c
  have lit (j : Fin F[c].length) :
      literalValue z (owner F ⟨c,j⟩,s ⟨c,j⟩)=decide (z (owner F ⟨c,j⟩)=s ⟨c,j⟩) := by
    cases hz : z (owner F ⟨c,j⟩) <;> cases hs : s ⟨c,j⟩ <;> simp [literalValue,hz]
  simp only [clauseValue,satisfied,List.any_eq_true,List.mem_ofFn]
  constructor
  · rintro ⟨_,⟨j,rfl⟩,hj⟩
    exact ⟨_,⟨j,rfl⟩,(lit j).symm ▸ hj⟩
  · rintro ⟨_,⟨j,rfl⟩,hj⟩
    exact ⟨_,⟨j,rfl⟩,(lit j) ▸ hj⟩

theorem count_polynomial :
    contraction (net (A:=A) F)=
      ∑z : V→Bool,∏c : Fin F.length,clause F c (fun p=>z (owner F p.val)) := by
  rw [net,subdivision]
  simp only [original,Fintype.prod_sum_type,tables]
  have h := WireCopies.contraction (owner F) (fun _ _=>(1 : MvPolynomial (Position F) A))
    (fun x=>∏c : Fin F.length,clause F c (fun p=>x p.val))
  simpa only [Finset.prod_const_one,one_mul] using h

theorem actual_count (s : FixedClause.Signs F) :
    eval (fun i=>(raw F i s : A)) (contraction (net (A:=A) F))=
      (Fintype.card {z : V→Bool // Holds (FixedClause.repaint F s) z} : A) := by
  rw [count_polynomial]
  simp only [map_sum,map_prod,clause_eval]
  have value (z : V→Bool) :
      (∏c : Fin F.length,if satisfied F s c (fun p=>z (owner F p.val)) then (1:A) else 0)=
        if Holds (FixedClause.repaint F s) z then 1 else 0 := by
    by_cases h : Holds (FixedClause.repaint F s) z
    · simp [(repaint_holds F s z).mp h,h]
    · obtain ⟨c,hc⟩ := Classical.not_forall.mp (mt (repaint_holds F s z).mpr h)
      rw [if_neg h]
      exact Finset.prod_eq_zero (mem_univ c) (if_neg hc)
  simp only [value]
  rw [←Finset.sum_filter]
  simp [Fintype.card_subtype]

#print axioms clause_eval
#print axioms repaint_holds
#print axioms actual_count

end Paper7.NativeSigns
