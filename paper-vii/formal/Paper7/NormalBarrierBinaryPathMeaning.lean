import Paper7.NormalBarrierBinaryPathEntry

/-! The field words selected for a block are precisely the original weights
at its consecutive witness indices. The physical worker returns the matrix
coefficient on the same two incident state words. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath
open StatePath LiteralBasis BinaryModulus QuadraticVerifier RankReduction.Tape QuotientRecovery.BinaryBasis
open Module NativeDfsControl.Files
open scoped BigOperators Classical

def word (w:ℕ) (v:K w):Row (n w+1):=packed ((chart (FieldModulus.coefficients (n w))).symm v)
theorem denotation (w:ℕ) (v:K w):decode (FieldModulus.coefficients (n w)) (word w v)=v:=by
  rw [←chart_word];change chart _ (fun i=>entry (packed _) i)=_
  simp only [entry_packed,LinearEquiv.apply_symm_apply]
theorem repr_row (w:ℕ) (r:Row (n w+1)) (k:Fin (degree w)):
    (B w).repr (decode (FieldModulus.coefficients (n w)) r) k=entry r ((finCongr (width w)).symm k):=by
  rw [B,Basis.repr_reindex_apply,coordinates,←chart_word,LinearEquiv.symm_apply_apply]
theorem readCoordinate (w:ℕ) (r:Row (n w+1)) (j:ℕ):
    Rows.column r j=if h:j<degree w then bit ((B w).repr (decode (FieldModulus.coefficients (n w)) r) ⟨j,h⟩) else false:=by
  by_cases h:j<degree w
  · let k:Fin (n w+1):=⟨j,by rw [width];exact h⟩
    rw [dif_pos h,repr_row]
    have eq:((finCongr (width w)).symm ⟨j,h⟩)=k:=Fin.ext rfl
    rw [eq];exact Rows.read_real r k
  · rw [dif_neg h];exact Rows.read_miss r j (by rw [width];omega)

def indices {w b:ℕ} (j:Fin (groups w b)):List (Fin w):=(List.finRange w).filter (fun i=>decide (block i=j))
theorem grouped {w b:ℕ} (j:Fin (groups w b)):(indices j).toFinset=members j:=by
  ext i;simp [indices,members]
theorem small {w b:ℕ} (j:Fin (groups w b)) (pos:0<b):(indices j).length≤b:=by
  have nd:(indices j).Nodup:=(List.nodup_finRange w).filter _
  rw [←List.toFinset_card_of_nodup nd,grouped];exact block_size pos j

def factors (w:ℕ) (z:Fin w→K w) (bits:Fin w→Bool) (j:Fin (groups w (bundleBits w))):=
  (indices j).map (fun i=>(bits i,word w (z i)))
theorem products (w:ℕ) (z:Fin w→K w) (bits:Fin w→Bool) (j:Fin (groups w (bundleBits w))):
    ((factors w z bits j).map (Rows.factor (FieldModulus.coefficients (n w)))).prod=multiplier z bits j:=by
  unfold factors multiplier
  have nd:(indices j).Nodup:=(List.nodup_finRange w).filter _
  rw [←grouped,List.prod_toFinset (fun i:Fin w=>if bits i then z i else 1) nd,List.map_map]
  apply congrArg List.prod;apply List.map_congr_left
  intro i _;change (if bits i then decode _ (word w (z i)) else 1)=_
  rw [denotation]

def worker (w:ℕ) (z:Fin w→K w) (bits:Fin w→Bool) (j:Fin (groups w (bundleBits w)))
    (s t:State (bundleBits w)):Rows.Query:=
  ⟨n w,FieldModulus.coefficients (n w),factors w z bits j,rank_ s,rank_ t⟩
theorem exactEntry (w:ℕ) (z:Fin w→K w) (bits:Fin w→Bool) (j:Fin (groups w (bundleBits w)))
    (s t:State (bundleBits w)):
    (worker w z bits j s t).value=bit (StatePath.entry (B w) (enough_states w) (multiplier z bits j) s t):=by
  let g:=FieldModulus.coefficients (n w)
  change Rows.column (Rows.advance g (factors w z bits j) (rank_ s)) (rank_ t)=_
  rw [readCoordinate,Rows.advance,Rows.decode_fold,products,StatePath.entry,valueCode,scalarCode]
  by_cases hi:rank_ s<degree w
  · let i:Fin (n w+1):=⟨rank_ s,by rw [width];exact hi⟩
    have unit_:decode g (Rows.oneAt (n w) (rank_ s))=B w ⟨rank_ s,hi⟩:=
      (Rows.decode_basis g i).trans (basis_power w ⟨rank_ s,hi⟩).symm
    rw [unit_,dif_pos hi,mul_comm (B w _)]
    by_cases ho:rank_ t<degree w <;>simp [ho,bit]
  · rw [Rows.decode_miss _ _ (by rw [width];omega),dif_neg hi,zero_mul,mul_zero]
    by_cases ho:rank_ t<degree w <;>simp [ho,bit]

end Paper7.NormalBarrier.BinaryPath
#print axioms Paper7.NormalBarrier.BinaryPath.exactEntry
