import Paper7.NormalBarrierStatePath

/-! The explicit product of the two-ended path factors is exactly the
recursive sum. Initial state bits are controlled by a local equality
predicate and final basis coordinates are read by one linear bit. -/

noncomputable section
namespace Paper7.NormalBarrier.StatePath
open scoped BigOperators
open Module
variable {K:Type*} [Field K] [Algebra Bit K] {e b:ℕ}

def chain (B:Basis (Fin e) Bit K) (room:e≤2^b) (outBit:K→ₗ[Bit]Bit) {m:ℕ} (a:Fin m→K)
    (q:Fin (m+1)→State b) : Bit :=
  (∏j:Fin m,entry B room (a j) (q j.castSucc) (q j.succ))*outBit (basisValue B room (q (Fin.last m)))

theorem chain_term (B:Basis (Fin e) Bit K) (room:e≤2^b) (outBit:K→ₗ[Bit]Bit) (xs:List K)
    (q:Fin (xs.length+1)→State b) :
    chain B room outBit (fun j:Fin xs.length => xs[j.val]) q =
      term B room outBit xs (q 0) (fun j => q j.succ) := by
  induction xs with
  | nil => simp [chain,term,Fin.last_zero]
  | cons a xs ih =>
    let tail := fun j:Fin (xs.length+1) => q j.succ
    have rest := ih tail
    unfold chain at rest ⊢
    change (∏j:Fin (xs.length+1),entry B room ((a::xs)[j.val]) (q j.castSucc) (q j.succ))*_= _
    rw [Fin.prod_univ_succ]
    simp only [List.getElem_cons_zero,List.getElem_cons_succ,Fin.val_zero,Fin.val_succ,
      Fin.castSucc_zero,Fin.succ_zero_eq_one',mul_assoc]
    convert congrArg (fun v:Bit => entry B room a (q 0) (q 1)*v) rest using 1

theorem chain_sum (B:Basis (Fin e) Bit K) (room:e≤2^b) (outBit:K→ₗ[Bit]Bit) (u:Fin e) (one:B u=1)
    {m:ℕ} (a:Fin m→K) :
    (∑q:Fin (m+1)→State b,if q 0=initial room u then chain B room outBit a q else 0)=outBit (∏i,a i) := by
  generalize eq:List.ofFn a=xs
  have len : xs.length=m := by rw [←eq,List.length_ofFn]
  subst m
  have terms : a=(fun j:Fin xs.length => xs[j.val]) := by
    funext j; have h := congrArg (fun ys:List K => ys[j.val]?) eq
    simpa [j.isLt] using h
  rw [terms]
  simp_rw [chain_term]
  rw [Minimax.word_sum xs.length]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rw [Finset.sum_eq_single (initial room u)]
  · simpa [←List.prod_ofFn] using pinned_path B room u one outBit xs
  · intro s _ h; simp [h]
  · simp

end Paper7.NormalBarrier.StatePath

#print axioms Paper7.NormalBarrier.StatePath.chain_sum
