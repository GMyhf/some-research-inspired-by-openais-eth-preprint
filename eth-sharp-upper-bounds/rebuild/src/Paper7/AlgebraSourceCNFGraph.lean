import Paper7.AlgebraSubdivision
import Paper7.CNFPortNetwork

/-! Literal occurrence wires of the actual ordinary CNF, its original
variable/equality and signed OR tables, every two-port subdivision and
every appended forced unit all have the stated weighted model sum. -/

namespace Paper7.SourceFormula

open CNFCloning CNFPortNetwork DefinitionalCNF SourceHost NativeNetwork
open scoped BigOperators

variable {R V W:Type} [CommRing R] [Fintype V]

abbrev Nodes (F:CNF V) := V ⊕ Fin F.length

def sideOwner (F:CNF V) (p:Position F×Bool) : Nodes F :=
  if p.2 then Sum.inr (clauseEnd F p.1) else Sum.inl (owner F p.1)

noncomputable def physicalTable (F:CNF V) (U:V→Bool→R) :
    (v:Nodes F)→({e:Position F×Bool // sideOwner F e=v}→Bool)→R
  | .inl v,x => WireCopies.table (owner F) U v (fun p=>x ⟨(p.val,false),congrArg Sum.inl p.property⟩)
  | .inr c,x => clauseTable F c (fun p=>x ⟨(p.val,true),congrArg Sum.inr p.property⟩)

theorem tensor_value (F:CNF V) (U:V→Bool→R) : original (sideOwner F) (physicalTable F U)=CNFPortNetwork.contraction F U := by
  simp only [original,CNFPortNetwork.contraction,Fintype.prod_sum_type,physicalTable]

theorem padded_formula [Fintype W] [DecidableEq W] (F:CNF V) (U:V→Bool→R)
    (row:Nodes F→W) (col:Position F→W) (H:ℕ) :
    NativeNetwork.contraction (combined (sideOwner F) row col H (physicalTable F U))=
      ∑z:{z:V→Bool // Holds F z},∏v,U v (z.val v) := by
  rw [preserve_original,tensor_value,models_sum]

theorem padded_count [Fintype W] [DecidableEq W] (F:CNF V)
    (row:Nodes F→W) (col:Position F→W) (H:ℕ) :
    NativeNetwork.contraction (combined (sideOwner F) row col H (physicalTable F (fun _ _=>(1:ℤ))))=
    (Fintype.card {z:V→Bool // Holds F z}:ℤ) := by rw [padded_formula];simp

#print axioms tensor_value
#print axioms padded_formula
#print axioms padded_count

end Paper7.SourceFormula
