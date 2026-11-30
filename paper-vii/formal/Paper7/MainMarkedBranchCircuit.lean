import Paper7.MainMarkedBranches

namespace Paper7.MainMarkedBranches
open TreeDescent FiniteArithmetic
open scoped BigOperators
variable {V R : Type} [DecidableEq V] [CommSemiring R]

/-- Only fixed marked bits occur in this prefix product. The already
compiled AL4 output for the free coordinates is multiplied by it once. -/
noncomputable def fixedCircuit (M S : Finset V) (a : S→Bool) : Circuit R (V×Bool) Unit :=
  (finiteProd fun v : ↥(M∩S) => Expr.atom (.inl
    (v.val,a ⟨v.val,(Finset.mem_inter.mp v.property).2⟩))).compile

theorem fixed_gates (M S : Finset V) (a : S→Bool) :
    (fixedCircuit (R:=R) M S a).gates=(M∩S).card := by
  simp [fixedCircuit,finiteProd_ops,Expr.ops]

theorem fixed_values (M S : Finset V) (a : S→Bool) (U : V×Bool→R) :
    evaluate (fixedCircuit M S a) U ()=
      ∏v : ↥(M∩S),U (v.val,a ⟨v.val,(Finset.mem_inter.mp v.property).2⟩) := by
  simp only [fixedCircuit,compiled_expr,finiteProd_value,exprValue,Sum.elim_inl]

theorem fixed_prefactor (M S : Finset V) (a : S→Bool) (U : V×Bool→R) :
    evaluate (fixedCircuit M S a) U ()=
      ∏v:S,if v.val∈M then U (v.val,a v) else 1 := by
  classical
  let bit := splice S a (fun _=>false)
  have sets : S.filter (fun v=>v∈M)=M∩S := by ext v;simp [and_comm]
  calc
    _ = ∏v : ↥(M∩S),U (v.val,a ⟨v.val,(Finset.mem_inter.mp v.property).2⟩) := fixed_values M S a U
    _ = ∏v∈M∩S,U (v,bit v) := by
      rw [←Finset.prod_coe_sort (M∩S) (fun v=>U (v,bit v))]
      apply Finset.prod_congr rfl
      intro v _
      change U (v.val,a ⟨v.val,(Finset.mem_inter.mp v.property).2⟩)=U (v.val,splice S a (fun _=>false) v.val)
      rw [splice,dif_pos (Finset.mem_inter.mp v.property).2]
    _ = ∏v∈S,if v∈M then U (v,bit v) else 1 := by rw [←Finset.prod_filter,sets]
    _ = ∏v:S,if v.val∈M then U (v.val,a v) else 1 := by
      rw [←Finset.prod_coe_sort S (fun v=>if v∈M then U (v,bit v) else 1)]
      apply Finset.prod_congr rfl
      intro v _
      simp only [bit,splice_fixed]

end Paper7.MainMarkedBranches
#print axioms Paper7.MainMarkedBranches.fixed_gates
#print axioms Paper7.MainMarkedBranches.fixed_prefactor
