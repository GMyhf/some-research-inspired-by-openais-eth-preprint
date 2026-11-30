import Paper7.NormalBarrierQuotientWalshTransform

/-! One selectable physical pass on the two genuine arithmetic banks
either tests nonzero words or compares every word with the first one.
The second head rewinds its reference word at every word boundary. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.CheckWords
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming

structure State_ where
  stopped : Bool
  rewind : Bool
  inside : Bool
  changed : Bool
def ctrl : Alphabet State_ 4 where
  put a := ![a.stopped,a.rewind,a.inside,a.changed]
  get v := ⟨v 0,v 1,v 2,v 3⟩
  exact _ := rfl
def fresh : State_ := ⟨false,false,false,false⟩
def expect (b : Bool) : State_ := ⟨false,false,true,b⟩
def back : State_ := ⟨false,true,false,false⟩
def stop : State_ := ⟨true,false,false,false⟩
def value (d : Digit) := d.elim false Prod.snd
def boundary (d : Digit) := d.elim true Prod.fst
def diff (same a b : Bool) := if same then xor a b else a
def verdict (same b : Bool) := if same then !b else b
def result (v : Option Bool) : Fin 4 → Bool := v.elim (fun _ => false) fun b => ![b,true,false,false]
def route (same : Bool) (m : State_) (a b : Digit) : Rule State_ (Option Bool) :=
  if m.stopped then ⟨m,1,1,none⟩ else if m.rewind then
    (if b.isSome then ⟨back,1,0,none⟩ else ⟨fresh,1,2,none⟩)
  else if m.inside && boundary a then ⟨back,1,0,some (some (verdict same m.changed))⟩
  else match a with
    | none => ⟨stop,1,1,none⟩
    | some (_,v) => ⟨expect (m.changed || diff same v (value b)),2,2,none⟩
def pass (same : Bool) : Schema State_ Digit Digit (Option Bool) 4 4 := ⟨ctrl,symbol,symbol,result,none,route same⟩
def machine (same : Bool) := haltMachine (pass same) State_.stopped

def compare_ (same : Bool) (flag : Bool) (xs : List (Bool×Bool)) :=
  xs.foldl (fun f v => f || diff same v.1 v.2) flag

theorem remaining (same : Bool) (xs : List (Bool×Bool)) (f g : ℤ → Digit) (i j : ℤ) (out : List (Option Bool)) (flag : Bool)
    (l : ∀ u : Fin xs.length, f (i+u.val)=some (false,(xs.get u).1))
    (r : ∀ u : Fin xs.length, value (g (j+u.val))=(xs.get u).2) :
    Runs (pass same) f g ⟨expect flag,i,j,out⟩ xs.length
      ⟨expect (compare_ same flag xs),i+xs.length,j+xs.length,out⟩ := by
  induction xs generalizing flag i j with
  | nil => simp only [compare_,List.foldl_nil,List.length_nil,Nat.cast_zero,add_zero];rfl
  | cons v xs ih =>
    have left : f i=some (false,v.1) := by simpa using l ⟨0,by simp⟩
    have right : value (g j)=v.2 := by simpa using r ⟨0,by simp⟩
    have first : Runs (pass same) f g ⟨expect flag,i,j,out⟩ 1 ⟨expect (flag||diff same v.1 v.2),i+1,j+1,out⟩ := by
      simpa only [next,pass,route,expect,boundary,left,right,Option.elim_some,Bool.and_false,Bool.false_eq_true,
        if_false,Option.toList_none,List.append_nil] using single (pass same) f g ⟨expect flag,i,j,out⟩
    have tail := ih (i+1) (j+1) (flag||diff same v.1 v.2)
      (fun u => by simpa [add_assoc,add_comm (1:ℤ) (u.val:ℤ)] using l u.succ)
      (fun u => by simpa [add_assoc,add_comm (1:ℤ) (u.val:ℤ)] using r u.succ)
    have all_ := first.chain (pass same) tail
    simpa only [compare_,List.foldl_cons,List.length_cons,Nat.cast_succ,add_assoc,add_comm (1:ℤ) (xs.length:ℤ),
      Nat.add_comm 1 xs.length] using all_

theorem rewinding (same : Bool) (f g : ℤ → Digit) (i : ℤ) (out : List (Option Bool)) (n : ℕ)
    (live : ∀ j<n,(g (j:ℕ)).isSome=true) :
    Runs (pass same) f g ⟨back,i,(n:ℤ)-1,out⟩ n ⟨back,i,(-1),out⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have flag := live n (Nat.lt_succ_self n)
    have one : Runs (pass same) f g ⟨back,i,(n:ℤ),out⟩ 1 ⟨back,i,(n:ℤ)-1,out⟩ := by
      simpa only [next,pass,route,back,Bool.false_eq_true,if_false,if_true,flag,Option.toList_none,List.append_nil,
        show displacement (1:Fin 3)=0 by rfl,add_zero,sub_eq_add_neg] using single (pass same) f g ⟨back,i,(n:ℤ),out⟩
    have full := one.chain (pass same) (ih (fun j hj => live j (by omega)))
    simpa only [Nat.cast_succ,add_sub_cancel_right,Nat.add_comm 1 n] using full

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.CheckWords

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.CheckWords.remaining
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.CheckWords.rewinding
