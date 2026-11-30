import Paper7.NormalBarrierQuotientWalshCompareBits

/-! A complete marked coefficient comparison includes the return to
the first reference bit. Each comparison appends one occupied result. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.CheckWords
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming

structure Row where
  head : Bool×Bool
  tail : List (Bool×Bool)
def Row.bits (b : Row) := b.head::b.tail
def edited (same : Bool) (b : Row) := compare_ same false b.bits
def winner (same : Bool) (b : Row) := verdict same (edited same b)
def price (n : ℕ) := 2*n+2

theorem word (same : Bool) (b : Row) (f g : ℤ → Digit) (p : ℤ) (text : List (Option Bool))
    (input : ∀ i : Fin b.bits.length, f (p+i.val) = some (decide (i.val=0),(b.bits.get i).1))
    (reference : ∀ i : Fin b.bits.length, g i.val = some (decide (i.val=0),(b.bits.get i).2))
    (cut : boundary (f (p+b.bits.length))=true) (origin : g (-1)=none) :
    Runs (pass same) f g ⟨fresh,p,0,text⟩ (price b.bits.length)
      ⟨fresh,p+b.bits.length,0,text++[some (winner same b)]⟩ := by
  let n := b.bits.length
  let mark_ := diff same b.head.1 b.head.2
  let printed := text++[some (winner same b)]
  have occupied : 0<n := Nat.zero_lt_succ _
  have left : f p=some (true,b.head.1) := by simpa [Row.bits] using input ⟨0,occupied⟩
  have right : g 0=some (true,b.head.2) := by simpa [Row.bits] using reference ⟨0,occupied⟩
  have first : Runs (pass same) f g ⟨fresh,p,0,text⟩ 1 ⟨expect mark_,p+1,1,text⟩ := by
    simpa only [next,pass,route,fresh,left,right,value,mark_,Bool.false_eq_true,if_false,Bool.false_and,
      Bool.false_or,Option.elim_some,Option.toList_none,List.append_nil] using single (pass same) f g ⟨fresh,p,0,text⟩
  have L (u : Fin b.tail.length) : f (p+1+u.val)=some (false,(b.tail.get u).1) := by
    have h := input u.succ
    have pos : p+1+u.val = p+(u.val+1:ℕ) := by omega
    rw [pos];simpa [Row.bits] using h
  have R (u : Fin b.tail.length) : value (g (1+u.val))=(b.tail.get u).2 := by
    have h := reference u.succ
    rw [show (1:ℤ)+u.val=(u.val+1:ℕ) by omega]
    rw [show g (u.val+1:ℕ)=some (false,(b.tail.get u).2) by simpa [Row.bits] using h];rfl
  have tail := remaining same b.tail f g (p+1) 1 text mark_ L R
  have after_ : Runs (pass same) f g ⟨fresh,p,0,text⟩ n ⟨expect (edited same b),p+n,n,text⟩ := by
    have through := first.chain (pass same) tail
    have eq_ : edited same b=compare_ same mark_ b.tail := by simp [edited,Row.bits,compare_,mark_]
    have count : n=b.tail.length+1 := rfl
    rw [count,eq_]
    simpa only [Nat.cast_succ,add_assoc,add_comm (1:ℤ) (b.tail.length:ℤ),Nat.add_comm 1 b.tail.length] using through
  have stop_ : Runs (pass same) f g ⟨expect (edited same b),p+n,n,text⟩ 1 ⟨back,p+n,(n:ℤ)-1,printed⟩ := by
    simpa only [next,pass,route,expect,cut,printed,winner,n,Bool.false_eq_true,if_false,Bool.true_and,if_true,
      Option.toList_some,show displacement (1:Fin 3)=0 by rfl,add_zero,sub_eq_add_neg] using
        single (pass same) f g ⟨expect (edited same b),p+n,n,text⟩
  have reset := rewinding same f g (p+n) printed n (by
    intro j hj;rw [show g (j:ℤ)=_ from reference ⟨j,hj⟩];rfl)
  have again : Runs (pass same) f g ⟨back,p+n,(-1),printed⟩ 1 ⟨fresh,p+n,0,printed⟩ := by
    simpa only [next,pass,route,back,origin,Bool.false_eq_true,if_false,if_true,Option.isSome_none,
      Option.toList_none,List.append_nil,show displacement (1:Fin 3)=0 by rfl,add_zero] using
        single (pass same) f g ⟨back,p+n,(-1),printed⟩
  have full := (after_.chain (pass same) stop_).chain (pass same) (reset.chain (pass same) again)
  exact (show n+1+(n+1)=price n by unfold price;omega) ▸ full

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.CheckWords

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.CheckWords.word
