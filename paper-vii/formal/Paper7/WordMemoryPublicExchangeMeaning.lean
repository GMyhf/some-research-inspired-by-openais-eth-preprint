import Paper7.WordMemoryPublicExchangeSource

/-! An exchange emits the old Boolean circuit's complete auxiliary
segment, writes its two ordered words back, and preserves the other data. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile
open MultiTape MultiTape.Interpreter MultiTape.Flat GateClauses
open Bitonic Bitonic.PublicAIG.Render

theorem exchange_meaning (w L R tmp : ℕ) (m : ℤ → Bool) (x y : Fin (2^w))
    (lo:L+w ≤ tmp) (hi:R+w ≤ tmp) (apart:L+w ≤ R ∨ R+w ≤ L)
    (left_:∀i:Fin w,m (L+i.val:ℕ)=bits (BitVec.ofFin x) i)
    (right_:∀i:Fin w,m (R+i.val:ℕ)=bits (BitVec.ofFin y) i):
    let E:=result (exchangeChunks w L R tmp) m
    E.2=PublicTrace.pairValues x y ∧ 
    (∀i:Fin w,E.1 (L+i.val:ℕ)=bits (BitVec.ofFin (min x y)) i) ∧ 
    (∀i:Fin w,E.1 (R+i.val:ℕ)=bits (BitVec.ofFin (max x y)) i) ∧ 
    ∀i:ℕ,i<tmp → (i<L ∨ L+w ≤ i) → (i<R ∨ R+w ≤ i) → E.1 i=m i:=by
  let C:=originalSwap w;let p:=twoPins L R (w:=w)
  let l:Fin w → Bool×Fin w:=Prod.mk false;let r:Fin w → Bool×Fin w:=Prod.mk true
  let v:=fun i=>sample m (p i)
  let mid:=rows 0 m (lower C p tmp).body
  let first_:=rows 0 mid (pulls w tmp L false)
  let last:=rows 0 first_ (pulls w tmp R true)
  have lowbits:v ∘ l=bits (BitVec.ofFin x):=by
    funext j;simpa [v,p,l,twoPins,sample] using left_ j
  have highbits:v ∘ r=bits (BitVec.ofFin y):=by
    funext j;simpa [v,p,r,twoPins,sample] using right_ j
  have fit (z : Bool×Fin w):(p z).cell<tmp:=by
    obtain ⟨side,i⟩:=z;have:=i.isLt;cases side <;>simp [p,twoPins] <;>omega
  have correct_:=correct C p tmp fit
  have output (s : Bool) (j : Fin w):mid (outputCell w tmp s j)=bits (BitVec.ofFin (if s then max x y else min x y)) j:=by
    have h:=congrFun (correct_.value m) (s,j)
    change sample mid ((lower (swap l r) p tmp).out (s,j))=(swap l r).run v (s,j) at h
    rw [payload,sample,Bool.xor_false,swap_run _ _ v x y lowbits highbits] at h
    exact h
  have state:(result (exchangeChunks w L R tmp) m).1=last:=by
    change rows 0 mid (pulls w tmp L false++pulls w tmp R true)=_;exact rows_append ..
  refine ⟨?_,?_,?_,?_⟩
  · have gates:C.gates=count w+6*w:=swap_size l r
    change (Chunk.mk (lower C p tmp).body (span tmp (count w+6*w))).bits m++([]++[])=_
    simp only [List.append_nil]
    rw [←gates,span_auxiliary C p tmp fit m]
    change GateClauses.values (swap l r) v=_
    rw [PublicTrace.swap_values,lowbits,highbits];rfl
  · intro j;rw [state]
    have gap:L+j.val<R ∨ R+w ≤ L+j.val:=by have:=j.isLt;omega
    exact (pull_keep w tmp R true first_ (L+j.val) gap).trans ((pull_write w tmp L false mid lo j).trans (output false j))
  · intro j;rw [state]
    have far:L+w ≤ outputCell w tmp true j:=by unfold outputCell;omega
    exact (pull_write w tmp R true first_ hi j).trans ((pull_keep w tmp L false mid _ (Or.inr far)).trans (output true j))
  · intro i before notL notR;rw [state]
    exact (pull_keep w tmp R true first_ i notR).trans
      ((pull_keep w tmp L false mid i notL).trans (unchanged m tmp _ correct_.above i before))

end Paper7.WordSimulation.PackedLog.Reply.PublicFile
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.exchange_meaning
