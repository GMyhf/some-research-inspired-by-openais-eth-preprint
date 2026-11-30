import Paper7.NativeDfsChildNames

namespace Paper7.NativeDfsNetwork
open NativeNetwork
open scoped BigOperators

variable {R:Type} [CommRing R] (T:Net R) {E V W:ℕ} (edge:T.E≃Fin E) (row:T.V≃Fin V) (col:T.W≃Fin W)
def reindex:Net R where
  E:=Fin E
  V:=Fin V
  W:=Fin W
  eFinite:=inferInstance
  vFinite:=inferInstance
  wFinite:=inferInstance
  left:=fun j=>row (T.left (edge.symm j))
  right:=fun j=>col (T.right (edge.symm j))
  lval:=fun v x=>T.lval (row.symm v) (x∘edge)
  rval:=fun w x=>T.rval (col.symm w) (x∘edge)
  llocal v x y agree:=T.llocal _ _ _ (fun e incident=>agree (edge e) (by rw [Equiv.symm_apply_apply,incident,Equiv.apply_symm_apply]))
  rlocal w x y agree:=T.rlocal _ _ _ (fun e incident=>agree (edge e) (by rw [Equiv.symm_apply_apply,incident,Equiv.apply_symm_apply]))

attribute [local instance] Classical.propDecidable

theorem reindexed:contraction (reindex T edge row col)=contraction T:=by
  let pull:(Fin E→Bool)≃(T.E→Bool):=Equiv.arrowCongr edge.symm (Equiv.refl _)
  unfold contraction
  rw [←pull.sum_comp (fun x=>(∏v,T.lval v x)*∏w,T.rval w x)]
  apply Finset.sum_congr (by ext; simp)
  intro x _
  apply congrArg₂ (·*·)
  · rw [←row.symm.prod_comp (fun v=>T.lval v (pull x))]
    exact Finset.prod_congr (by ext; simp) (fun _ _=>rfl)
  · rw [←col.symm.prod_comp (fun w=>T.rval w (pull x))]
    exact Finset.prod_congr (by ext; simp) (fun _ _=>rfl)

end Paper7.NativeDfsNetwork
#print axioms Paper7.NativeDfsNetwork.reindexed
