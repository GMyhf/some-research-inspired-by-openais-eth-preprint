import Paper7.NormalBarrierSparseCountMasks

noncomputable section
namespace Paper7.NormalBarrier.SparseCount
open CircuitEncoding LowWeight LowWeight.Physical
def assignments (C:Circuit (Fin w)):=Fintype.card {x:Fin w→Bool // C.eval x=true}
def zeros (x:Fin w→Bool):Finset (Fin w):=Finset.univ.filter (fun i=>x i=false)
theorem as_input (x:Fin w→Bool):indicator (zeros x)ᶜ=x:=by
  funext i;simp only [indicator,Finset.mem_compl,zeros,Finset.mem_filter,Finset.mem_univ,true_and]
  cases x i <;>rfl
theorem from_zeros (D:Finset (Fin w)):zeros (indicator Dᶜ)=D:=by
  ext i;simp [zeros,indicator]
theorem original_equiv (C:Circuit (Fin w)) (D:Finset (Fin w)):
    binaryValue (SparseLearner.sourceTerms C) D≠0 ↔ C.eval (indicator Dᶜ)=true:=by
  rw [←SparseLearner.source_value];change SparseBudget.bitValue (C.eval (indicator Dᶜ))≠0 ↔ _
  cases C.eval (indicator Dᶜ) <;>decide
theorem original_models (C:Circuit (Fin w)):trueCount (SparseLearner.sourceTerms C)=assignments C:=by
  classical
  let T:=SparseLearner.sourceTerms C
  let e:{D:Finset (Fin w) // D∈Finset.univ.filter (fun s=>binaryValue T s≠0)}≃{x:Fin w→Bool // C.eval x=true}:=
    {toFun:=fun D=>⟨indicator D.valᶜ,(original_equiv C D.val).mp (Finset.mem_filter.mp D.property).2⟩
     invFun:=fun x=>⟨zeros x.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(original_equiv C _).mpr (by rw [as_input];exact x.property)⟩⟩
     left_inv:=fun D=>Subtype.ext (from_zeros D.val)
     right_inv:=fun x=>Subtype.ext (as_input x.val)}
  exact (Fintype.card_coe _).symm.trans (Fintype.card_congr e)

theorem fits (C:Circuit (Fin w)):assignments C<2^(w+1):=by
  have bound:Fintype.card {x:Fin w→Bool // C.eval x=true}≤Fintype.card (Fin w→Bool):=Fintype.card_subtype_le _
  have pos:0<2^w:=by positivity
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at bound
  change Fintype.card {x:Fin w→Bool // C.eval x=true}<_;rw [pow_succ];omega

end Paper7.NormalBarrier.SparseCount
#print axioms Paper7.NormalBarrier.SparseCount.original_models
#print axioms Paper7.NormalBarrier.SparseCount.fits
