import Paper7.NativeFrequencyFlagStep

/-! Read every original choice field and write its actual equality
flag once. The result depends only on the real input cells. -/
namespace Paper7.NativeFrequency
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def fieldT:Term 7:=(Term.var 3).plus (((Term.var 0).plus (.constant 1)).times (.var 6))
def destT:Term 7:=(Term.var 4).plus (.var 6)
def inner:Family 7:=step (.var 0) (.var 1) fieldT destT (.var 5)
def prefixRows (v:Fin 6→ℕ) (count:ℕ):List Row:=
  (List.range count).flatMap (fun j=>inner.rows (extend v j))
def flagsFamily:Family 6:=.each (.var 2) inner

theorem prefix_value (s candidate N fields dest cap:ℕ) (m:ℤ→Bool)
    (fieldsfit:fields+(s+1)*N≤dest) (room:dest+N≤cap+1)
    (count:ℕ) (within:count≤N):
    let v:Fin 6→ℕ:=![s,candidate,N,fields,dest,cap]
    let out:=rows 0 m (prefixRows v count)
    (∀q:ℕ,q≤cap → (q<dest ∨ dest+count≤q) → out q=m q) ∧
      ∀j,j<count → out (dest+j:ℕ)=decide (view m (fields+(s+1)*j) (s+1)=
        (BitStream.low (s+1) candidate []).reverse):=by
  let v:Fin 6→ℕ:=![s,candidate,N,fields,dest,cap]
  induction count with
  | zero=>
    simp only [prefixRows,List.range_zero,List.flatMap_nil,rows,Nat.not_lt_zero,IsEmpty.forall_iff,implies_true,and_true]
  | succ i ih=>
    have first:=ih (by omega)
    let mid:=rows 0 m (prefixRows v i)
    have end_:fields+(s+1)*i+(s+1)≤dest:=by
      have h:=Nat.mul_le_mul_left (s+1) (show i+1≤N by omega)
      rw [Nat.mul_add,Nat.mul_one] at h;omega
    have field_:view mid (fields+(s+1)*i) (s+1)=view m (fields+(s+1)*i) (s+1):=by
      apply view_congr
      intro j hj
      exact first.1 _ (by omega) (Or.inl (by omega))
    have rawStep:=step_value (.var 0) (.var 1) fieldT destT (.var 5) (extend v i) mid
    simp only [fieldT,destT,Term.plus,Term.times_value,Term.eval,Bin.eval] at rawStep
    have done_:=rawStep (by change fields+(s+1)*i+s+1≤cap+1;omega)
    change rows 0 mid (inner.rows (extend v i)) (dest+i:ℕ)=
      decide (view mid (fields+(s+1)*i) (s+1)=(BitStream.low (s+1) candidate []).reverse) ∧
      (∀q:ℕ,q≤cap → q≠dest+i → rows 0 mid (inner.rows (extend v i)) q=mid q) at done_
    rw [field_] at done_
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

theorem flags_value (s candidate N fields dest cap:ℕ) (m:ℤ→Bool)
    (fieldsfit:fields+(s+1)*N≤dest) (room:dest+N≤cap+1):
    let out:=rows 0 m (flagsFamily.rows ![s,candidate,N,fields,dest,cap])
    (∀q:ℕ,q<dest → out q=m q) ∧
      ∀j,j<N → out (dest+j:ℕ)=decide (view m (fields+(s+1)*j) (s+1)=
        (BitStream.low (s+1) candidate []).reverse):=by
  have all_:=prefix_value s candidate N fields dest cap m fieldsfit room N le_rfl
  exact ⟨fun q hq=>all_.1 q (by omega) (Or.inl hq),all_.2⟩

#print axioms flags_value
end Paper7.NativeFrequency
