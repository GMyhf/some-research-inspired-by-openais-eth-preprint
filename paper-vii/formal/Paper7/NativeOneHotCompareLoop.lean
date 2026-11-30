import Paper7.NativeOneHotCompareStep
import Paper7.NativeFieldChoiceLoop

/-! Compare a real binary value against the actual one-hot count.
All possible count positions are visited; the accumulated bit is true
exactly for equality, including zero and out-of-range binary values. -/
namespace Paper7.NativeOneHotCompare
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def oneT:Term 7:=(Term.var 3).plus (.var 6)
def inner:Family 7:=step (.var 0) (.var 6) (.var 2) oneT (.var 4) (.var 5)
def prefixRows (v:Fin 6→ℕ) (length:ℕ):List Row:=
  (List.range length).flatMap (fun j=>inner.rows (extend v j))
def family:Family 6:=.each ((Term.var 1).plus (.constant 1)) inner

theorem prefix_value (s N field oneHot acc cap x count:ℕ) (m:ℤ→Bool)
    (width:N+1≤2^(s+1)) (bound:x<2^(s+1)) (_counted:count≤N)
    (fieldfit:field+(s+1)≤acc) (onefit:oneHot+(N+1)≤acc) (room:acc≤cap)
    (input:view m field (s+1)=(BitStream.low (s+1) x []).reverse)
    (one_:∀j,j≤N → m (oneHot+j:ℕ)=decide (j=count)) (initial:m acc=false)
    (length:ℕ) (within:length≤N+1):
    let v:Fin 6→ℕ:=![s,N,field,oneHot,acc,cap]
    let out:=rows 0 m (prefixRows v length)
    (∀q:ℕ,q≤cap → q≠acc → out q=m q) ∧
      out acc=if count<length then decide (x=count) else false:=by
  let v:Fin 6→ℕ:=![s,N,field,oneHot,acc,cap]
  induction length with
  | zero=>
    simp only [prefixRows,List.range_zero,List.flatMap_nil,rows,Nat.not_lt_zero,if_false]
    exact ⟨fun _ _ _=>by trivial,initial⟩
  | succ i ih=>
    have first:=ih (by omega)
    let mid:=rows 0 m (prefixRows v i)
    have field_:view mid field (s+1)=(BitStream.low (s+1) x []).reverse:=by
      apply Eq.trans ?_ input
      apply view_congr;intro j hj
      exact first.1 _ (by omega) (by omega)
    have one__:mid (oneHot+i:ℕ)=decide (i=count):=(first.1 _ (by omega) (by omega)).trans (one_ i (by omega))
    have step_:=step_value (.var 0) (.var 6) (.var 2) oneT (.var 4) (.var 5) (extend v i) mid
    simp only [oneT,Term.plus,Term.eval,Bin.eval] at step_
    have done_:=step_ (by change field+s+1≤cap+1;omega) (by change oneHot+i≤cap;omega) room
    change rows 0 mid (inner.rows (extend v i)) acc=
      (mid acc || (mid (oneHot+i:ℕ) && decide (view mid field (s+1)=(BitStream.low (s+1) i []).reverse))) ∧
      (∀q:ℕ,q≤cap → q≠acc → rows 0 mid (inner.rows (extend v i)) q=mid q) at done_
    simp only [field_,NativeFieldChoice.padded_injective _ _ _ bound (show i<2^(s+1) by omega),one__] at done_
    have split:prefixRows v (i+1)=prefixRows v i++inner.rows (extend v i):=by
      simp only [prefixRows,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    dsimp only
    rw [split,rows_append]
    refine ⟨fun q hq ne=>(done_.2 q hq ne).trans (first.1 q hq ne),?_⟩
    have current_:mid acc=if count < i then decide (x=count) else false:=first.2
    rw [done_.1,current_]
    by_cases now:i=count
    · subst i
      simp only [lt_irrefl,if_false,decide_true,Bool.true_and,Bool.false_or,if_pos (Nat.lt_succ_self _)]
    · simp only [now,decide_false,Bool.false_and,Bool.or_false]
      by_cases earlier:count < i
      · rw [if_pos earlier,if_pos (by omega : count < i+1)]
      · rw [if_neg earlier,if_neg (by omega : ¬count < i+1)]

theorem value (s N field oneHot acc cap x count:ℕ) (m:ℤ→Bool)
    (width:N+1≤2^(s+1)) (bound:x<2^(s+1)) (counted:count≤N)
    (fieldfit:field+(s+1)≤acc) (onefit:oneHot+(N+1)≤acc) (room:acc≤cap)
    (input:view m field (s+1)=(BitStream.low (s+1) x []).reverse)
    (one_:∀j,j≤N → m (oneHot+j:ℕ)=decide (j=count)) (initial:m acc=false):
    let out:=rows 0 m (family.rows ![s,N,field,oneHot,acc,cap])
    (∀q:ℕ,q≤cap → q≠acc → out q=m q) ∧ out acc=decide (x=count):=by
  have all_:=prefix_value s N field oneHot acc cap x count m width bound counted fieldfit onefit room input one_ initial (N+1) le_rfl
  simpa only [if_pos (show count<N+1 by omega)] using all_

#print axioms value
end Paper7.NativeOneHotCompare
