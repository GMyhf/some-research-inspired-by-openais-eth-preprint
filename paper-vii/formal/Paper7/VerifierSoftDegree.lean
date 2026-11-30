import Paper7.VerifierSoft
import Paper7.CNFWitnessDegree
import Paper7.UniversalSize

namespace Paper7.VerifierSoftDegree

open MvPolynomial VerifierSoft CNFArithmeticWitness TruthComposition
open scoped BigOperators Classical

variable {I K : Type} [Fintype I] [Field K]

theorem degree (f : (I → Bool) → Bool) :
    (polynomial (R:=K) f).totalDegree≤Fintype.card I := by
  apply totalDegree_finsetSum_le
  intro x _
  by_cases h : f x=true
  · rw [if_pos h]
    apply (totalDegree_finset_prod _ _).trans
    simp
  · rw [if_neg h]
    simp

theorem literals_width {V : Type} (F : DefinitionalCNF.CNF V)
    (h : ∀ c∈F,c.length≤3) : literals F≤3*F.length := by
  induction F with
  | nil => simp [literals]
  | cons c F ih =>
    have hc := h c (by simp)
    have hh := ih (fun d hd => h d (by simp [hd]))
    simp only [literals,List.map_cons,List.sum_cons,List.length_cons] at hh ⊢
    omega

theorem gate_bound (c : Circuit I) :
    (witness (R:=K) (TruthCNF.withOutput c.body c.output) Sum.inl).compile.gates≤
      48*c.length+6*Fintype.card I+13 := by
  have hh := cost (R:=K) (TruthCNF.withOutput c.body c.output) (Sum.inl : I → I⊕Fin c.length)
  have hs := TruthCNF.output_size c.body c.output
  have hl := literals_width _ hs.2
  omega

theorem degree_bound (c : Circuit I) :
    ((witness (R:=K) (TruthCNF.withOutput c.body c.output) Sum.inl).compile.evalMap C X ()).totalDegree≤
      12*c.length+2*Fintype.card I+3 := by
  have hh := CNFWitnessDegree.degree (K:=K) (TruthCNF.withOutput c.body c.output) (Sum.inl : I → I⊕Fin c.length)
  have hs := TruthCNF.output_size c.body c.output
  have hl := literals_width _ hs.2
  omega

#print axioms degree
#print axioms gate_bound
#print axioms degree_bound

end Paper7.VerifierSoftDegree
