import Paper7.NativeInputFilterStep
import Paper7.NativeMatrixRowSource

/-! One fixed loop writes exactly one filtered bit for each original
real column. Every retained tile field and original bit remains intact. -/
namespace Paper7.NativeInputFilter
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def fieldTerm:Term 8:=(Term.var 3).plus (((Term.var 0).plus (.constant 1)).times (.var 7))
def inputTerm:Term 8:=(Term.var 4).plus (.var 7)
def destTerm:Term 8:=(Term.var 5).plus (.var 7)
def inner:Family 8:=step (.var 0) (.var 1) fieldTerm inputTerm destTerm (.var 6)
def prefixRows (v:Fin 7→ℕ) (count:ℕ):List Row:=
  (List.range count).flatMap (fun j=>inner.rows (extend v j))
def family:Family 7:=.each (.var 2) inner

theorem prefix_value (s tile N fields inputs dest cap:ℕ) (m:ℤ→Bool)
    (source:ℕ→ℕ) (bits:ℕ→Bool) (target:tile<2^(s+1))
    (bounds:∀j,j<N → source j<2^(s+1))
    (fieldsfit:fields+(s+1)*N≤dest) (inputsfit:inputs+N≤dest) (room:dest+N≤cap+1)
    (fields_:∀j,j<N → view m (fields+(s+1)*j) (s+1)=(BitStream.low (s+1) (source j) []).reverse)
    (bits_:∀j,j<N → m (inputs+j:ℕ)=bits j) (count:ℕ) (within:count≤N):
    let v:Fin 7→ℕ:=![s,tile,N,fields,inputs,dest,cap]
    let out:=rows 0 m (prefixRows v count)
    (∀q:ℕ,q≤cap → (q<dest ∨ dest+count≤q) → out q=m q) ∧
      ∀j,j<count → out (dest+j:ℕ)=(bits j && decide (source j=tile)):=by
  let v:Fin 7→ℕ:=![s,tile,N,fields,inputs,dest,cap]
  induction count with
  | zero=>
    simp only [prefixRows,List.range_zero,List.flatMap_nil,rows,Nat.not_lt_zero,IsEmpty.forall_iff,implies_true,and_true]
  | succ i ih=>
    have first:=ih (by omega)
    let mid:=rows 0 m (prefixRows v i)
    have low (q:ℕ) (hq:q<dest):mid q=m q:=first.1 q (by omega) (Or.inl hq)
    have end_:fields+(s+1)*i+(s+1)≤dest:=by
      have h:=Nat.mul_le_mul_left (s+1) (show i+1≤N by omega)
      rw [Nat.mul_add,Nat.mul_one] at h
      omega
    have tile_:view mid (fields+(s+1)*i) (s+1)=(BitStream.low (s+1) (source i) []).reverse:=by
      apply Eq.trans ?_ (fields_ i (by omega))
      apply view_congr
      intro j hj
      exact low _ (by omega)
    have bit_:mid (inputs+i:ℕ)=bits i:=(low _ (by omega)).trans (bits_ i (by omega))
    have rawStep:=step_value (.var 0) (.var 1) fieldTerm inputTerm destTerm (.var 6) (extend v i) mid
    simp only [fieldTerm,inputTerm,destTerm,Term.plus,Term.times_value,Term.eval,Bin.eval] at rawStep
    have done_:=rawStep (by change fields+(s+1)*i+s+1≤cap+1;omega)
      (by change inputs+i≤cap;omega)
    change rows 0 mid (inner.rows (extend v i)) (dest+i:ℕ)=
      (mid (inputs+i:ℕ) && decide (view mid (fields+(s+1)*i) (s+1)=
        (BitStream.low (s+1) tile []).reverse)) ∧
      (∀q:ℕ,q≤cap → q≠dest+i → rows 0 mid (inner.rows (extend v i)) q=mid q) at done_
    simp only [bit_,tile_,NativeFieldChoice.padded_injective _ _ _ (bounds i (by omega)) target] at done_
    have split:prefixRows v (i+1)=prefixRows v i++inner.rows (extend v i):=by
      simp only [prefixRows,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    dsimp only
    rw [split,rows_append]
    refine ⟨?_,?_⟩
    · intro q hq away
      exact (done_.2 q hq (by omega)).trans (first.1 q hq (by omega))
    · intro j hj
      by_cases old:j < i
      · exact (done_.2 (dest+j) (by omega) (by omega)).trans (first.2 j old)
      · have eq:j=i:=by omega
        subst j
        exact done_.1

theorem value (s tile N fields inputs dest cap:ℕ) (m:ℤ→Bool)
    (source:ℕ→ℕ) (bits:ℕ→Bool) (target:tile<2^(s+1))
    (bounds:∀j,j<N → source j<2^(s+1))
    (fieldsfit:fields+(s+1)*N≤dest) (inputsfit:inputs+N≤dest) (room:dest+N≤cap+1)
    (fields_:∀j,j<N → view m (fields+(s+1)*j) (s+1)=(BitStream.low (s+1) (source j) []).reverse)
    (bits_:∀j,j<N → m (inputs+j:ℕ)=bits j):
    let out:=rows 0 m (family.rows ![s,tile,N,fields,inputs,dest,cap])
    (∀q:ℕ,q<dest → out q=m q) ∧
      view out dest N=NativeMoment.flagFile N (fun j=>bits j && decide (source j=tile)):=by
  have all_:=prefix_value s tile N fields inputs dest cap m source bits target bounds fieldsfit inputsfit room fields_ bits_ N le_rfl
  dsimp only
  refine ⟨fun q hq=>all_.1 q (by omega) (Or.inl hq),?_⟩
  rw [view_ofFn]
  apply congrArg List.ofFn
  funext j
  exact all_.2 j.val j.isLt

#print axioms value
end Paper7.NativeInputFilter
