import Paper7.AlgebraShadowChart

/-! The genuine local Cauchy deformation is a polynomial over the
actual working ring, with the original graph degree bound. This also
holds directly in finite word and jet rings. -/
noncomputable section
namespace Paper7.NativeLocalDeformation
open NativeNetwork NativePackets NativeCauchy NativeDeformation FinitePrecision Polynomial Finset
open scoped Polynomial BigOperators

variable {R:Type} [CommRing R] {a B:ℕ} {N:Net R} (F:Packing N a B)

def polynomial (t:Word (a+1)):R[X]:=
  deformation F.P (C∘leftValue F) (C∘rightValue F)
    (fun _ i j=>localKernel R (origin a) t (address F.P i j))

theorem evaluated (t:Word (a+1)) (z:R):(polynomial F t).eval z=
    deformation F.P (leftValue F) (rightValue F) (weights F.P t z):=by
  change (evalRingHom z) (deformation F.P _ _ _)=_
  rw [deformation_map]
  simp only [Function.comp_def,coe_evalRingHom,eval_C,←probe_eval]
  rfl

theorem degree (t:Word (a+1)):(polynomial F t).natDegree≤wires F.P*(2^(a+1)-1):=by
  unfold polynomial deformation
  apply natDegree_sum_le_of_forall_le
  intro x _
  apply natDegree_sum_le_of_forall_le
  intro y _
  unfold Function.comp
  rw [←map_mul]
  apply (natDegree_C_mul_le ..).trans ((natDegree_prod_le ..).trans _)
  rw [wires,sum_mul]
  apply sum_le_sum
  intro k _
  apply (natDegree_prod_le ..).trans
  calc
    _≤∑_i:Fin (F.P.rows k),(2^(a+1)-1):=by
      apply sum_le_sum
      intro i _
      have formDegree:(form F.P (fun _ i j=>localKernel R (origin a) t (address F.P i j)) k (x k) i).natDegree≤2^(a+1)-1:=by
        apply natDegree_sum_le_of_forall_le
        intro j _
        split
        · exact local_degree (origin a) t (address F.P i j)
        · simp
      split
      · exact formDegree
      · exact (natDegree_sub_le ..).trans (max_le (by simp) formDegree)
    _=_:=by simp

theorem retained_chart {u:ℕ} (t:NativeMesh.Points a u):polynomial F t.val=NativeShadow.localPoly F t:=rfl

end Paper7.NativeLocalDeformation
#print axioms Paper7.NativeLocalDeformation.evaluated
#print axioms Paper7.NativeLocalDeformation.degree
