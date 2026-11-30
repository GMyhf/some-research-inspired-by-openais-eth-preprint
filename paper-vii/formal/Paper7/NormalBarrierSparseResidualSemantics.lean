import Paper7.NormalBarrierSparseResidualScan
import Paper7.NormalBarrierSparseCanonicalInput

namespace Paper7.NormalBarrier.SparseResidual
open LowWeight LowWeight.Physical CircuitEncoding
open CapacityPatternsFinite (informationSet mem_informationSet)
open SparseBudget (bitValue bit_read)
open SparseRecognition (Support F)
theorem as_zeros (A:Support w):zerosOf w (asList A)=A:=by
  ext i;simp [zerosOf,indicator_at,indicator]

theorem zeros_read (xs:List Bool) (hw:xs.length=w):asList (zerosOf w xs)=xs:=by
  have h:indicator (zerosOf w xs)=inputs w xs:=by funext j;simp [indicator,zerosOf,inputs]
  rw [asList,h,inputs_file xs w hw]

theorem exists_states (F:Support w→Bool) (d:ℕ):
    (states w d).any (fun xs=>F (zerosOf w xs))=true ↔ ∃A:Support w,A.card≤d ∧ F A=true:=by
  constructor
  · intro yes;obtain ⟨xs,p,hit⟩:=List.any_eq_true.mp yes;let A:=zerosOf w xs
    obtain ⟨wid,wt⟩:=(listed w d xs).mp p
    have len:(asList A).count true≤d:=(zeros_read xs wid) ▸ wt
    exact ⟨A,(cardinal A).symm.trans_le len,hit⟩
  · rintro ⟨A,small,hit⟩
    exact List.any_eq_true.mpr ⟨asList A,(listed w d _).mpr ⟨List.length_ofFn,(cardinal A).trans_le small⟩,by rwa [as_zeros]⟩

def value (C:Circuit (Fin w)) (f:ℕ→Support w) (n:ℕ) (D:Support w):F:=bitValue (residual C f n Dᶜ)

theorem exact_test (C:Circuit (Fin w)) (Z O:Support w) (n t:ℕ) (f:ℕ→Support w):
    testValue C Z O n (SparsePhysical.radius w t) f=NormalBarrier.test t (value C f n) Z O:=by
  let k:=SparsePhysical.radius w t;let y:=fun D:Support w=>residual C f n (pinned Z O D)ᶜ
  have source:(testValue C Z O n k f=true) ↔ ∃D:Support w,D.card≤k ∧ y D=true:=exists_states y k
  apply Bool.eq_iff_iff.mpr;apply source.trans
  change _↔(informationSet (Fin w) (min (Fintype.card (Fin w)) (Nat.log 2 t))).toList.any _=true
  rw [Fintype.card_fin,List.any_eq_true]
  simp only [Finset.mem_toList,mem_informationSet,value,bit_read]
  rfl

end Paper7.NormalBarrier.SparseResidual
#print axioms Paper7.NormalBarrier.SparseResidual.exact_test

