import Paper7.NormalBarrierLiteralBasis

/-! The low-bit-first edge bundle is an actual binary number. Out-of-range row
and column numbers give zero. Valid codes select literal powers of the root of
the single public irreducible polynomial. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath
open StatePath Module QuadraticVerifier
open scoped Classical

def rank_ {b:ℕ} (s:State b):ℕ:=Isolation.digits s
theorem split_left {e b:ℕ} (room:e≤2^b) (s:State b) (h:rank_ s<e):
    split room s=.inl ⟨rank_ s,h⟩:=by
  apply finSumFinEquiv.injective
  change finSumFinEquiv (finSumFinEquiv.symm ((finCongr _) (number b s)))=_
  rw [Equiv.apply_symm_apply,finSumFinEquiv_apply_left]
  exact Fin.ext rfl

theorem split_right {e b:ℕ} (room:e≤2^b) (s:State b) (h:e≤rank_ s):
    ∃q:Fin (2^b-e),split room s=.inr q:=by
  have cap:rank_ s<2^b:=Isolation.digits_lt s
  let q:Fin (2^b-e):=⟨rank_ s-e,by omega⟩
  refine ⟨q,finSumFinEquiv.injective ?_⟩
  change finSumFinEquiv (finSumFinEquiv.symm ((finCongr _) (number b s)))=_
  rw [Equiv.apply_symm_apply,finSumFinEquiv_apply_right]
  apply Fin.ext;change rank_ s=e+(rank_ s-e);omega

variable {K:Type*} [Field K] [Algebra Bit K] {e b:ℕ} (B:Basis (Fin e) Bit K) (room:e≤2^b)
theorem valueCode (s:State b):basisValue B room s=if h:rank_ s<e then B ⟨rank_ s,h⟩ else 0:=by
  by_cases h:rank_ s<e
  · simp only [basisValue,split_left room s h,Sum.elim_inl,dif_pos h]
  · obtain ⟨q,qh⟩:=split_right room s (Nat.le_of_not_gt h)
    simp only [basisValue,qh,Sum.elim_inr,dif_neg h]
theorem scalarCode (v:K) (s:State b):coefficient B room v s=if h:rank_ s<e then B.repr v ⟨rank_ s,h⟩ else 0:=by
  by_cases h:rank_ s<e
  · simp only [coefficient,split_left room s h,Sum.elim_inl,dif_pos h]
  · obtain ⟨q,qh⟩:=split_right room s (Nat.le_of_not_gt h)
    simp only [coefficient,qh,Sum.elim_inr,dif_neg h]
theorem matrix (v:K) (s t:State b):
    entry B room v s t=if i:rank_ s<e then if j:rank_ t<e then B.repr (v*B ⟨rank_ s,i⟩) ⟨rank_ t,j⟩ else 0 else 0:=by
  rw [entry,valueCode,scalarCode]
  by_cases i:rank_ s<e <;>by_cases j:rank_ t<e <;>simp [i,j]
theorem startCode (u:Fin e) (s:State b):s=initial room u ↔ rank_ s=u.val:=by
  constructor
  · intro eq_;have spl:split room s=.inl u:=by rw [eq_,initial,Equiv.apply_symm_apply]
    have ein:=congrArg finSumFinEquiv spl
    change finSumFinEquiv (finSumFinEquiv.symm ((finCongr _) (number b s)))=_ at ein
    rw [Equiv.apply_symm_apply,finSumFinEquiv_apply_left] at ein
    exact congrArg Fin.val ein
  · intro h;apply (split room).injective
    rw [initial,Equiv.apply_symm_apply,split_left room s (h.trans_lt u.isLt)]
    exact congrArg Sum.inl (Fin.ext h)
theorem endCode (f:Fin e→Bit) (s:State b):
    dual B f (basisValue B room s)=if h:rank_ s<e then f ⟨rank_ s,h⟩ else 0:=by
  rw [valueCode];by_cases h:rank_ s<e <;>simp [h,dual]
end Paper7.NormalBarrier.BinaryPath
#print axioms Paper7.NormalBarrier.BinaryPath.matrix
#print axioms Paper7.NormalBarrier.BinaryPath.startCode
