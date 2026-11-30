import Paper7.HamiltonianBooleanWeights

/-! At family level existential Boolean summation preserves polynomial
size of the clauses, genuine occurrences, and projection indices. -/
noncomputable section
namespace Paper7.HamiltonianBooleanWeights
open HamiltonianFactor HamiltonianNetwork HamiltonianWeights DefinitionalCNF MvPolynomial TreeDescent
open AlgebraicFamilies PolynomialBounds
open scoped BigOperators Classical
variable {I J K V:Type} [Field K] [Fintype V]

omit [Field K] in
theorem clause_size (F:CNF V) (w:V→Bool→Wire K (I⊕J)):
    (original F w).length≤F.length+Fintype.card V*2 ∧
    PermissionDiagonalOrder.total (original F w)≤PermissionDiagonalOrder.total F+Fintype.card V*4:=by
  have short (i:V×Bool):(restriction w i).length≤1:=by
    unfold restriction;rcases w i.1 i.2 with (u|v)|k <;>simp
  have words (i:V×Bool):PermissionDiagonalOrder.total (restriction w i)≤2:=by
    unfold restriction;rcases w i.1 i.2 with (u|v)|k <;>simp [PermissionDiagonalOrder.total]
  have c:=all_length (restriction w) short
  have h:=all_total (restriction w) words
  simp only [Fintype.card_prod,Fintype.card_bool,mul_one] at c h
  constructor
  · simpa [original,DefinitionalCNF.rename] using Nat.add_le_add_left c F.length
  · unfold original PermissionDiagonalOrder.total
    rw [List.map_append,List.sum_append]
    have same:((DefinitionalCNF.rename (Sum.inl:V→V⊕J) F).map List.length).sum=(F.map List.length).sum:=by
      simp [DefinitionalCNF.rename,List.map_map,Function.comp_def]
    rw [same];apply Nat.add_le_add_left
    unfold PermissionDiagonalOrder.total at h;omega

variable {f g:Family K} {Aux:ℕ→Type} [∀n,Fintype (Aux n)]

/-- The circuit-witness polynomial before summing its independently
chosen Boolean inputs. Its variable family is literally X⊕Y. -/
def formalFamily (f:Family K) (Aux:ℕ→Type) [∀n,Fintype (Aux n)] (p:∀n,MvPolynomial (f.Var n⊕Aux n) K):Family K:=
  ⟨fun n=>f.Var n⊕Aux n,fun _=>inferInstance,p⟩

def summation {p:∀n,MvPolynomial (f.Var n⊕Aux n) K} (w:CNFWitness (formalFamily f Aux (K:=K) p))
    (small:Bounded (fun n=>Fintype.card (Aux n)))
    (answer:∀n,(∑ y : Aux n → Bool,bitMap y (p n))=f.polynomial n):CNFWitness f:=by
  let B:=fun n=>Fin (w.count n)⊕Aux n
  let e:=fun n=>Fintype.equivFin (B n)
  let u:=fun n=>(w.weight n : Fin (w.count n)→Bool→Wire K (f.Var n⊕Aux n))
  let form:=fun n=>original (w.formula n) (u n)
  refine {
    count := fun n=>Fintype.card (B n)
    formula := fun n=>DefinitionalCNF.rename (e n) (form n)
    weight := fun n j=>weight (u n) ((e n).symm j)
    var_bound := ?_
    clauses := ?_
    occurrences := ?_
    exact_ := ?_ }
  · simpa only [B,Fintype.card_sum,Fintype.card_fin] using add w.var_bound small
  · apply PolynomialBounds.mono (g:=fun n=>(w.formula n).length+w.count n*2)
    · intro n;rw [CNFRenumber.clauses];simpa only [Fintype.card_fin] using (clause_size (w.formula n) (u n)).1
    · exact add w.clauses (mul w.var_bound (const 2))
  · apply PolynomialBounds.mono (g:=fun n=>PermissionDiagonalOrder.total (w.formula n)+w.count n*4)
    · intro n;unfold PermissionDiagonalOrder.total;rw [CNFRenumber.literals]
      simpa only [Fintype.card_fin] using (clause_size (w.formula n) (u n)).2
    · exact add w.occurrences (mul w.var_bound (const 4))
  · intro n
    trans ∑z:{z//Holds (form n) z},∏k,Wire.evalMap C X (weight (u n) k (z.val k))
    · exact (allSum (fun _=>rfl)).trans ((CNFRenumber.weighted (form n) (e n) (fun k b=>Wire.evalMap C X (weight (u n) k b))).trans (allSum (fun _=>rfl)))
    · rw [show (∑z:{z//Holds (form n) z},∏k,Wire.evalMap C X (weight (u n) k (z.val k)))=_ from value (w.formula n) (u n)]
      rw [←answer n];apply Finset.sum_congr rfl;intro y _;apply congrArg (bitMap y)
      exact (allSum (fun _=>rfl)).trans (w.exact_ n)

end Paper7.HamiltonianBooleanWeights
#print axioms Paper7.HamiltonianBooleanWeights.summation
