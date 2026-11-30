import Paper7.NormalBarrierBinaryPathMeaning

/-! A gate's copied witness ports, in emitted order, are the contiguous
interval of old witness numbers beginning at its block number times b. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath
open StatePath LiteralBasis QuadraticVerifier BinaryModulus QuotientRecovery.BinaryBasis
open scoped BigOperators Classical
def first {w b:ℕ} (j:Fin (groups w b)):=j.val*b
def arity {w b:ℕ} (j:Fin (groups w b)):=min b (w-first j)
def member {w b:ℕ} (j:Fin (groups w b)) (a:Fin (arity j)):Fin w:=
  ⟨first j+a.val,by have h:=a.isLt.trans_le (Nat.min_le_right b (w-first j));omega⟩
theorem ascending {w b:ℕ} (j:Fin (groups w b)):Function.Injective (member j):=by
  intro a c eq_;apply Fin.ext;exact Nat.add_left_cancel (congrArg Fin.val eq_)
theorem same_block {w b:ℕ} (hb:0<b) (j:Fin (groups w b)) (a:Fin (arity j)):block (member j a)=j:=by
  apply Fin.ext
  have hi:a.val<b:=a.isLt.trans_le (Nat.min_le_left ..)
  change (j.val*b+a.val)/b=j.val
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ hb,Nat.div_eq_of_lt hi,Nat.zero_add]
theorem covers {w b:ℕ} (hb:0<b) (j:Fin (groups w b)) (i:Fin w) (same:block i=j):
    ∃a:Fin (arity j),member j a=i:=by
  have q:i.val/b=j.val:=congrArg Fin.val same
  have h:=Nat.div_add_mod i.val b;rw [q,Nat.mul_comm b j.val] at h
  have lo:i.val%b<b:=Nat.mod_lt _ hb
  have range:i.val%b<w-first j:=by have:=i.isLt;unfold first;omega
  let a:Fin (arity j):=⟨i.val%b,lt_min lo range⟩
  exact ⟨a,Fin.ext h⟩
theorem extent {w b:ℕ} (j:Fin (groups w b)):arity j≤b:=Nat.min_le_left .. 
def interval {w b:ℕ} (j:Fin (groups w b)):=List.ofFn (member j)
theorem listed {w b:ℕ} (hb:0<b) (j:Fin (groups w b)):(interval j).toFinset=members j:=by
  ext i;simp only [interval,members,List.mem_toFinset,List.mem_ofFn,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun ⟨a,eq_⟩=>eq_ ▸ same_block hb j a,covers hb j i⟩
theorem distinct {w b:ℕ} (j:Fin (groups w b)):(interval j).Nodup:=
  List.nodup_ofFn.mpr (ascending j)
def intervalFactors (w:ℕ) (z:Fin w→K w) (bits:Fin w→Bool) (j:Fin (groups w (bundleBits w))):=
  List.ofFn (fun a=>(bits (member j a),word w (z (member j a))))
theorem interval_product (w:ℕ) (z:Fin w→K w) (bits:Fin w→Bool) (j:Fin (groups w (bundleBits w))):
    ((intervalFactors w z bits j).map (Rows.factor (FieldModulus.coefficients (n w)))).prod=multiplier z bits j:=by
  unfold multiplier;rw [←listed (bundle_pos w),List.prod_toFinset _ (distinct j)]
  simp only [intervalFactors,interval,List.map_ofFn,Rows.factor,denotation,Function.comp_def]
def job (w:ℕ) (z:Fin w→K w) (bits:Fin w→Bool) (j:Fin (groups w (bundleBits w)))
    (s t:State (bundleBits w)):Rows.Query:=
  ⟨n w,FieldModulus.coefficients (n w),intervalFactors w z bits j,rank_ s,rank_ t⟩
theorem job_value (w:ℕ) (z:Fin w→K w) (bits:Fin w→Bool) (j:Fin (groups w (bundleBits w))) (s t:State (bundleBits w)):
    (job w z bits j s t).value=(worker w z bits j s t).value:=by
  let g:=FieldModulus.coefficients (n w)
  change Rows.column (Rows.advance g (intervalFactors w z bits j) (rank_ s)) (rank_ t)=
    Rows.column (Rows.advance g (factors w z bits j) (rank_ s)) (rank_ t)
  simp only [readCoordinate,Rows.advance,Rows.decode_fold,interval_product,products,g]
end Paper7.NormalBarrier.BinaryPath
#print axioms Paper7.NormalBarrier.BinaryPath.covers
#print axioms Paper7.NormalBarrier.BinaryPath.job_value
